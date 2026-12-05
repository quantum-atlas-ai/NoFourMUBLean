import KernelAtlas.X.SC175.ReplaySteps
import KernelAtlas.X.SC175.L2Data
import KernelAtlas.X.SC175.HintData.Cell07_04
import KernelAtlas.Tangent2L
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay07_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

private theorem prepend {f : CT → List ℕ → Option (List ℕ)} {v : CT} {vs : List CT} {start next final : List ℕ}
    (first : f v start = some next) (rest : allH vs f next = some final) :
    allH (v::vs) f start = some final := by
  change (f v start).bind (allH vs f) = some final
  rw [first]
  exact rest

private noncomputable def run_root (v : CT) : List ℕ → Option (List ℕ) :=
  top4L cfg t2cfg (leafLH labs2 labT2 408) (((cfg.W0.add T1_7.v).add T2_4.v).add v.v) T1_7 T2_4 v L4 L5

private theorem ok_root_0 : run_root T3_0 suffix0 = some suffix2 := by decide +kernel

private theorem ok_root_1 : run_root T3_1 suffix2 = some suffix14 := by decide +kernel

private noncomputable def run_root_2 (v : CT) : List ℕ → Option (List ℕ) :=
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add v.v) T1_7 T2_4 T3_2 v L5

private theorem ok_root_2_0 : run_root_2 T4_0 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_1 : run_root_2 T4_1 suffix14 = some suffix14 := by decide +kernel

private theorem ok_root_2_2 : run_root_2 T4_2 suffix14 = some suffix27 := by decide +kernel

private noncomputable def run_root_2_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add v.v) T1_7 T2_4 T3_2 T4_3 v

private theorem ok_root_2_3_0 : run_root_2_3 T5_0 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_3_1 : run_root_2_3 T5_1 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_3_2 : run_root_2_3 T5_2 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_3_3 : run_root_2_3 T5_3 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_3_4 : run_root_2_3 T5_4 suffix27 = some suffix27 := by decide +kernel

private theorem ok_root_2_3_5 : run_root_2_3 T5_5 suffix27 = some suffix33 := by decide +kernel

private theorem ok_root_2_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.l suffix34 = some suffix55 := by decide +kernel

private theorem ok_root_2_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_6.r suffix55 = some suffix120 := by decide +kernel

private theorem ok_root_2_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.l suffix120 = some suffix125 := by decide +kernel

private theorem ok_root_2_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_6.r suffix125 = some suffix194 := by decide +kernel

private theorem ok_root_2_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.l suffix194 = some suffix312 := by decide +kernel

private theorem ok_root_2_3_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l suffix313 = some suffix324 := by decide +kernel

private theorem ok_root_2_3_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r suffix324 = some suffix325 := by decide +kernel

private theorem ok_root_2_3_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l suffix325 = some suffix358 := by decide +kernel

private theorem ok_root_2_3_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r suffix358 = some suffix389 := by decide +kernel

private theorem ok_root_2_3_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l suffix389 = some suffix396 := by decide +kernel

private theorem ok_root_2_3_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r suffix396 = some suffix397 := by decide +kernel

private theorem ok_root_2_3_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l suffix397 = some suffix430 := by decide +kernel

private theorem ok_root_2_3_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r suffix430 = some suffix463 := by decide +kernel

private theorem ok_root_2_3_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l suffix463 = some suffix464 := by decide +kernel

private theorem ok_root_2_3_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r suffix464 = some suffix464 := by decide +kernel

private theorem ok_root_2_3_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l suffix464 = some suffix476 := by decide +kernel

private theorem ok_root_2_3_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r suffix476 = some suffix477 := by decide +kernel

private theorem ok_root_2_3_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l suffix477 = some suffix478 := by decide +kernel

private theorem ok_root_2_3_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r suffix478 = some suffix479 := by decide +kernel

private theorem ok_root_2_3_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l suffix479 = some suffix499 := by decide +kernel

private theorem ok_root_2_3_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r suffix499 = some suffix518 := by decide +kernel

private theorem ok_root_2_3_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.l suffix518 = some suffix519 := by decide +kernel

private theorem ok_root_2_3_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.l T5_6.r.r suffix519 = some suffix520 := by decide +kernel

private theorem ok_root_2_3_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.l suffix520 = some suffix550 := by decide +kernel

private theorem ok_root_2_3_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.l.r T5_6.r.r suffix550 = some suffix572 := by decide +kernel

private theorem ok_root_2_3_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.l suffix572 = some suffix573 := by decide +kernel

private theorem ok_root_2_3_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.l T5_6.r.r suffix573 = some suffix574 := by decide +kernel

private theorem ok_root_2_3_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.l suffix574 = some suffix601 := by decide +kernel

private theorem ok_root_2_3_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.l.r T5_6.r.r suffix601 = some suffix624 := by decide +kernel

private theorem ok_root_2_3_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.l suffix624 = some suffix625 := by decide +kernel

private theorem ok_root_2_3_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.l T5_6.r.r suffix625 = some suffix625 := by decide +kernel

private theorem ok_root_2_3_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.l suffix625 = some suffix634 := by decide +kernel

private theorem ok_root_2_3_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.l.r T5_6.r.r suffix634 = some suffix639 := by decide +kernel

private theorem ok_root_2_3_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.l suffix639 = some suffix640 := by decide +kernel

private theorem ok_root_2_3_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.l T5_6.r.r suffix640 = some suffix640 := by decide +kernel

private theorem ok_root_2_3_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.l suffix640 = some suffix659 := by decide +kernel

private theorem ok_root_2_3_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.l.r T5_6.r.r suffix659 = some suffix673 := by decide +kernel

private theorem ok_root_2_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.r suffix312 = some suffix673 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.l T5_6.r suffix313 = some suffix673
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix518)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix463)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix325)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix324)
            · exact ok_root_2_3_6_b5_b0
            · exact ok_root_2_3_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix358)
            · exact ok_root_2_3_6_b5_b2
            · exact ok_root_2_3_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix397)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix396)
            · exact ok_root_2_3_6_b5_b4
            · exact ok_root_2_3_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix430)
            · exact ok_root_2_3_6_b5_b6
            · exact ok_root_2_3_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix477)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix464)
            · exact ok_root_2_3_6_b5_b8
            · exact ok_root_2_3_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix476)
            · exact ok_root_2_3_6_b5_b10
            · exact ok_root_2_3_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix479)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix478)
            · exact ok_root_2_3_6_b5_b12
            · exact ok_root_2_3_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix499)
            · exact ok_root_2_3_6_b5_b14
            · exact ok_root_2_3_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix624)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix520)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix519)
            · exact ok_root_2_3_6_b5_b16
            · exact ok_root_2_3_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix550)
            · exact ok_root_2_3_6_b5_b18
            · exact ok_root_2_3_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix574)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix573)
            · exact ok_root_2_3_6_b5_b20
            · exact ok_root_2_3_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix601)
            · exact ok_root_2_3_6_b5_b22
            · exact ok_root_2_3_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix639)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix625)
            · exact ok_root_2_3_6_b5_b24
            · exact ok_root_2_3_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix634)
            · exact ok_root_2_3_6_b5_b26
            · exact ok_root_2_3_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix640)
            · exact ok_root_2_3_6_b5_b28
            · exact ok_root_2_3_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix659)
            · exact ok_root_2_3_6_b5_b30
            · exact ok_root_2_3_6_b5_b31

private theorem ok_root_2_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.l suffix673 = some suffix882 := by decide +kernel

private theorem ok_root_2_3_6_b7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix883 = some suffix916 := by decide +kernel

private theorem ok_root_2_3_6_b7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix916 = some suffix949 := by decide +kernel

private theorem ok_root_2_3_6_b7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix949 = some suffix980 := by decide +kernel

private theorem ok_root_2_3_6_b7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix980 = some suffix1013 := by decide +kernel

private theorem ok_root_2_3_6_b7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1013 = some suffix1046 := by decide +kernel

private theorem ok_root_2_3_6_b7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1046 = some suffix1079 := by decide +kernel

private theorem ok_root_2_3_6_b7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1079 = some suffix1112 := by decide +kernel

private theorem ok_root_2_3_6_b7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1112 = some suffix1145 := by decide +kernel

private theorem ok_root_2_3_6_b7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1145 = some suffix1168 := by decide +kernel

private theorem ok_root_2_3_6_b7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1168 = some suffix1169 := by decide +kernel

private theorem ok_root_2_3_6_b7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1169 = some suffix1170 := by decide +kernel

private theorem ok_root_2_3_6_b7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1170 = some suffix1171 := by decide +kernel

private theorem ok_root_2_3_6_b7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1171 = some suffix1204 := by decide +kernel

private theorem ok_root_2_3_6_b7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1204 = some suffix1237 := by decide +kernel

private theorem ok_root_2_3_6_b7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix1237 = some suffix1270 := by decide +kernel

private theorem ok_root_2_3_6_b7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix1270 = some suffix1303 := by decide +kernel

private theorem ok_root_2_3_6_b7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.l suffix1303 = some suffix1334 := by decide +kernel

private theorem ok_root_2_3_6_b7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_6.r.r suffix1334 = some suffix1367 := by decide +kernel

private theorem ok_root_2_3_6_b7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.l suffix1367 = some suffix1388 := by decide +kernel

private theorem ok_root_2_3_6_b7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_6.r.r suffix1388 = some suffix1421 := by decide +kernel

private theorem ok_root_2_3_6_b7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.l suffix1421 = some suffix1454 := by decide +kernel

private theorem ok_root_2_3_6_b7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_6.r.r suffix1454 = some suffix1487 := by decide +kernel

private theorem ok_root_2_3_6_b7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.l suffix1487 = some suffix1520 := by decide +kernel

private theorem ok_root_2_3_6_b7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_6.r.r suffix1520 = some suffix1553 := by decide +kernel

private theorem ok_root_2_3_6_b7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.l suffix1553 = some suffix1574 := by decide +kernel

private theorem ok_root_2_3_6_b7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_6.r.r suffix1574 = some suffix1597 := by decide +kernel

private theorem ok_root_2_3_6_b7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.l suffix1597 = some suffix1598 := by decide +kernel

private theorem ok_root_2_3_6_b7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_6.r.r suffix1598 = some suffix1599 := by decide +kernel

private theorem ok_root_2_3_6_b7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.l suffix1599 = some suffix1632 := by decide +kernel

private theorem ok_root_2_3_6_b7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_6.r.r suffix1632 = some suffix1665 := by decide +kernel

private theorem ok_root_2_3_6_b7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.l suffix1665 = some suffix1697 := by decide +kernel

private theorem ok_root_2_3_6_b7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_6.r.r suffix1697 = some suffix1730 := by decide +kernel

private theorem ok_root_2_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.r suffix882 = some suffix1730 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.r T5_6.r suffix883 = some suffix1730
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1303)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1145)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1013)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix949)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix916)
            · exact ok_root_2_3_6_b7_b0
            · exact ok_root_2_3_6_b7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix980)
            · exact ok_root_2_3_6_b7_b2
            · exact ok_root_2_3_6_b7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1079)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1046)
            · exact ok_root_2_3_6_b7_b4
            · exact ok_root_2_3_6_b7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1112)
            · exact ok_root_2_3_6_b7_b6
            · exact ok_root_2_3_6_b7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1171)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1169)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1168)
            · exact ok_root_2_3_6_b7_b8
            · exact ok_root_2_3_6_b7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1170)
            · exact ok_root_2_3_6_b7_b10
            · exact ok_root_2_3_6_b7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1237)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1204)
            · exact ok_root_2_3_6_b7_b12
            · exact ok_root_2_3_6_b7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1270)
            · exact ok_root_2_3_6_b7_b14
            · exact ok_root_2_3_6_b7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1553)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1421)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1367)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1334)
            · exact ok_root_2_3_6_b7_b16
            · exact ok_root_2_3_6_b7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1388)
            · exact ok_root_2_3_6_b7_b18
            · exact ok_root_2_3_6_b7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1487)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1454)
            · exact ok_root_2_3_6_b7_b20
            · exact ok_root_2_3_6_b7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1520)
            · exact ok_root_2_3_6_b7_b22
            · exact ok_root_2_3_6_b7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1599)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1597)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1574)
            · exact ok_root_2_3_6_b7_b24
            · exact ok_root_2_3_6_b7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1598)
            · exact ok_root_2_3_6_b7_b26
            · exact ok_root_2_3_6_b7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1665)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1632)
            · exact ok_root_2_3_6_b7_b28
            · exact ok_root_2_3_6_b7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1697)
            · exact ok_root_2_3_6_b7_b30
            · exact ok_root_2_3_6_b7_b31

private theorem ok_root_2_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.l suffix1730 = some suffix1731 := by decide +kernel

private theorem ok_root_2_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_6.r suffix1731 = some suffix1732 := by decide +kernel

private theorem ok_root_2_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.l suffix1732 = some suffix1732 := by decide +kernel

private theorem ok_root_2_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_6.r suffix1732 = some suffix1733 := by decide +kernel

private theorem ok_root_2_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.l suffix1733 = some suffix1736 := by decide +kernel

private theorem ok_root_2_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_6.r suffix1736 = some suffix1742 := by decide +kernel

private theorem ok_root_2_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.l suffix1742 = some suffix1747 := by decide +kernel

private theorem ok_root_2_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_6.r suffix1747 = some suffix1774 := by decide +kernel

private theorem ok_root_2_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.l suffix1774 = some suffix1775 := by decide +kernel

private theorem ok_root_2_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_6.r suffix1775 = some suffix1778 := by decide +kernel

private theorem ok_root_2_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.l suffix1778 = some suffix1779 := by decide +kernel

private theorem ok_root_2_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_6.r suffix1779 = some suffix1783 := by decide +kernel

private theorem ok_root_2_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.l suffix1783 = some suffix1788 := by decide +kernel

private theorem ok_root_2_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_6.r suffix1788 = some suffix1797 := by decide +kernel

private theorem ok_root_2_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.l suffix1797 = some suffix1804 := by decide +kernel

private theorem ok_root_2_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_6.r suffix1804 = some suffix1839 := by decide +kernel

private theorem ok_root_2_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.l suffix1839 = some suffix1840 := by decide +kernel

private theorem ok_root_2_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_6.r suffix1840 = some suffix1841 := by decide +kernel

private theorem ok_root_2_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.l suffix1841 = some suffix1841 := by decide +kernel

private theorem ok_root_2_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_6.r suffix1841 = some suffix1842 := by decide +kernel

private theorem ok_root_2_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.l suffix1842 = some suffix1843 := by decide +kernel

private theorem ok_root_2_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_6.r suffix1843 = some suffix1846 := by decide +kernel

private theorem ok_root_2_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.l suffix1846 = some suffix1848 := by decide +kernel

private theorem ok_root_2_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_6.r suffix1848 = some suffix1859 := by decide +kernel

private theorem ok_root_2_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_6.v) T1_7 T2_4 T3_2 T4_3 T5_6 suffix33 = some suffix1859 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_3 T5_6 suffix34 = some suffix1859
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1774)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1730)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix194)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix55)
            · exact ok_root_2_3_6_b0
            · exact ok_root_2_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix125)
            · exact ok_root_2_3_6_b2
            · exact ok_root_2_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix673)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix312)
            · exact ok_root_2_3_6_b4
            · exact ok_root_2_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix882)
            · exact ok_root_2_3_6_b6
            · exact ok_root_2_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1733)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1731)
            · exact ok_root_2_3_6_b8
            · exact ok_root_2_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1732)
            · exact ok_root_2_3_6_b10
            · exact ok_root_2_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1742)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1736)
            · exact ok_root_2_3_6_b12
            · exact ok_root_2_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1747)
            · exact ok_root_2_3_6_b14
            · exact ok_root_2_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1839)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1778)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1775)
            · exact ok_root_2_3_6_b16
            · exact ok_root_2_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1779)
            · exact ok_root_2_3_6_b18
            · exact ok_root_2_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1788)
            · exact ok_root_2_3_6_b20
            · exact ok_root_2_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1804)
            · exact ok_root_2_3_6_b22
            · exact ok_root_2_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1842)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1840)
            · exact ok_root_2_3_6_b24
            · exact ok_root_2_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1841)
            · exact ok_root_2_3_6_b26
            · exact ok_root_2_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1846)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1843)
            · exact ok_root_2_3_6_b28
            · exact ok_root_2_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1848)
            · exact ok_root_2_3_6_b30
            · exact ok_root_2_3_6_b31

private theorem ok_root_2_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.l suffix1860 = some suffix1863 := by decide +kernel

private theorem ok_root_2_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.l T5_7.r suffix1863 = some suffix1863 := by decide +kernel

private theorem ok_root_2_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.l suffix1863 = some suffix1874 := by decide +kernel

private theorem ok_root_2_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_3.r T5_7.r suffix1874 = some suffix1875 := by decide +kernel

private theorem ok_root_2_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.l suffix1875 = some suffix1885 := by decide +kernel

private theorem ok_root_2_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.l T5_7.r suffix1885 = some suffix1885 := by decide +kernel

private theorem ok_root_2_3_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix1886 = some suffix1918 := by decide +kernel

private theorem ok_root_2_3_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix1918 = some suffix1919 := by decide +kernel

private theorem ok_root_2_3_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix1919 = some suffix1952 := by decide +kernel

private theorem ok_root_2_3_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix1952 = some suffix1953 := by decide +kernel

private theorem ok_root_2_3_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix1953 = some suffix1986 := by decide +kernel

private theorem ok_root_2_3_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix1986 = some suffix1987 := by decide +kernel

private theorem ok_root_2_3_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix1987 = some suffix2020 := by decide +kernel

private theorem ok_root_2_3_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2020 = some suffix2021 := by decide +kernel

private theorem ok_root_2_3_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2021 = some suffix2022 := by decide +kernel

private theorem ok_root_2_3_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2022 = some suffix2023 := by decide +kernel

private theorem ok_root_2_3_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2023 = some suffix2024 := by decide +kernel

private theorem ok_root_2_3_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2024 = some suffix2025 := by decide +kernel

private theorem ok_root_2_3_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2025 = some suffix2054 := by decide +kernel

private theorem ok_root_2_3_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2054 = some suffix2055 := by decide +kernel

private theorem ok_root_2_3_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2055 = some suffix2088 := by decide +kernel

private theorem ok_root_2_3_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2088 = some suffix2089 := by decide +kernel

private theorem ok_root_2_3_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.l suffix2089 = some suffix2090 := by decide +kernel

private theorem ok_root_2_3_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.l T5_7.l.r suffix2090 = some suffix2091 := by decide +kernel

private theorem ok_root_2_3_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.l suffix2091 = some suffix2092 := by decide +kernel

private theorem ok_root_2_3_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_3.r.r T5_7.l.r suffix2092 = some suffix2093 := by decide +kernel

private theorem ok_root_2_3_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.l suffix2093 = some suffix2125 := by decide +kernel

private theorem ok_root_2_3_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.l T5_7.l.r suffix2125 = some suffix2126 := by decide +kernel

private theorem ok_root_2_3_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.l suffix2126 = some suffix2159 := by decide +kernel

private theorem ok_root_2_3_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_3.r.r T5_7.l.r suffix2159 = some suffix2160 := by decide +kernel

private theorem ok_root_2_3_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.l suffix2160 = some suffix2161 := by decide +kernel

private theorem ok_root_2_3_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.l T5_7.l.r suffix2161 = some suffix2162 := by decide +kernel

private theorem ok_root_2_3_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.l suffix2162 = some suffix2163 := by decide +kernel

private theorem ok_root_2_3_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_3.r.r T5_7.l.r suffix2163 = some suffix2164 := by decide +kernel

private theorem ok_root_2_3_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.l suffix2164 = some suffix2189 := by decide +kernel

private theorem ok_root_2_3_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.l T5_7.l.r suffix2189 = some suffix2190 := by decide +kernel

private theorem ok_root_2_3_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.l suffix2190 = some suffix2223 := by decide +kernel

private theorem ok_root_2_3_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_3.r.r T5_7.l.r suffix2223 = some suffix2224 := by decide +kernel

private theorem ok_root_2_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.l suffix1885 = some suffix2224 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.l suffix1886 = some suffix2224
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2089)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2021)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1953)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1918)
            · exact ok_root_2_3_7_b6_b0
            · exact ok_root_2_3_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1952)
            · exact ok_root_2_3_7_b6_b2
            · exact ok_root_2_3_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1987)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1986)
            · exact ok_root_2_3_7_b6_b4
            · exact ok_root_2_3_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2020)
            · exact ok_root_2_3_7_b6_b6
            · exact ok_root_2_3_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2025)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2023)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2022)
            · exact ok_root_2_3_7_b6_b8
            · exact ok_root_2_3_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2024)
            · exact ok_root_2_3_7_b6_b10
            · exact ok_root_2_3_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2055)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2054)
            · exact ok_root_2_3_7_b6_b12
            · exact ok_root_2_3_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2088)
            · exact ok_root_2_3_7_b6_b14
            · exact ok_root_2_3_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2160)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2093)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2091)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2090)
            · exact ok_root_2_3_7_b6_b16
            · exact ok_root_2_3_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2092)
            · exact ok_root_2_3_7_b6_b18
            · exact ok_root_2_3_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2126)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2125)
            · exact ok_root_2_3_7_b6_b20
            · exact ok_root_2_3_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2159)
            · exact ok_root_2_3_7_b6_b22
            · exact ok_root_2_3_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2164)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2162)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2161)
            · exact ok_root_2_3_7_b6_b24
            · exact ok_root_2_3_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2163)
            · exact ok_root_2_3_7_b6_b26
            · exact ok_root_2_3_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2189)
            · exact ok_root_2_3_7_b6_b28
            · exact ok_root_2_3_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2223)
            · exact ok_root_2_3_7_b6_b30
            · exact ok_root_2_3_7_b6_b31

private theorem ok_root_2_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_3.r T5_7.r suffix2224 = some suffix2225 := by decide +kernel

private theorem ok_root_2_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.l suffix2225 = some suffix2225 := by decide +kernel

private theorem ok_root_2_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.l T5_7.r suffix2225 = some suffix2225 := by decide +kernel

private theorem ok_root_2_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.l suffix2225 = some suffix2226 := by decide +kernel

private theorem ok_root_2_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_3.r T5_7.r suffix2226 = some suffix2226 := by decide +kernel

private theorem ok_root_2_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.l suffix2226 = some suffix2227 := by decide +kernel

private theorem ok_root_2_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.l T5_7.r suffix2227 = some suffix2227 := by decide +kernel

private theorem ok_root_2_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.l suffix2227 = some suffix2237 := by decide +kernel

private theorem ok_root_2_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_3.r T5_7.r suffix2237 = some suffix2237 := by decide +kernel

private theorem ok_root_2_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.l suffix2237 = some suffix2238 := by decide +kernel

private theorem ok_root_2_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.l T5_7.r suffix2238 = some suffix2238 := by decide +kernel

private theorem ok_root_2_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.l suffix2238 = some suffix2239 := by decide +kernel

private theorem ok_root_2_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_3.r T5_7.r suffix2239 = some suffix2239 := by decide +kernel

private theorem ok_root_2_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.l suffix2239 = some suffix2240 := by decide +kernel

private theorem ok_root_2_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.l T5_7.r suffix2240 = some suffix2240 := by decide +kernel

private theorem ok_root_2_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.l suffix2240 = some suffix2255 := by decide +kernel

private theorem ok_root_2_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_3.r T5_7.r suffix2255 = some suffix2256 := by decide +kernel

private theorem ok_root_2_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.l suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_2_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.l T5_7.r suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_2_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.l suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_2_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_3.r T5_7.r suffix2256 = some suffix2256 := by decide +kernel

private theorem ok_root_2_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.l suffix2256 = some suffix2257 := by decide +kernel

private theorem ok_root_2_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.l T5_7.r suffix2257 = some suffix2257 := by decide +kernel

private theorem ok_root_2_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.l suffix2257 = some suffix2258 := by decide +kernel

private theorem ok_root_2_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_3.r T5_7.r suffix2258 = some suffix2258 := by decide +kernel

private theorem ok_root_2_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_3.v).add T5_7.v) T1_7 T2_4 T3_2 T4_3 T5_7 suffix1859 = some suffix2258 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_3 T5_7 suffix1860 = some suffix2258
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1875)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1863)
            · exact ok_root_2_3_7_b0
            · exact ok_root_2_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1874)
            · exact ok_root_2_3_7_b2
            · exact ok_root_2_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix1885)
            · exact ok_root_2_3_7_b4
            · exact ok_root_2_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2224)
            · exact ok_root_2_3_7_b6
            · exact ok_root_2_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2225)
            · exact ok_root_2_3_7_b8
            · exact ok_root_2_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2226)
            · exact ok_root_2_3_7_b10
            · exact ok_root_2_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2227)
            · exact ok_root_2_3_7_b12
            · exact ok_root_2_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2237)
            · exact ok_root_2_3_7_b14
            · exact ok_root_2_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2238)
            · exact ok_root_2_3_7_b16
            · exact ok_root_2_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2239)
            · exact ok_root_2_3_7_b18
            · exact ok_root_2_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2240)
            · exact ok_root_2_3_7_b20
            · exact ok_root_2_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2255)
            · exact ok_root_2_3_7_b22
            · exact ok_root_2_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_3_7_b24
            · exact ok_root_2_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2256)
            · exact ok_root_2_3_7_b26
            · exact ok_root_2_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2257)
            · exact ok_root_2_3_7_b28
            · exact ok_root_2_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2258)
            · exact ok_root_2_3_7_b30
            · exact ok_root_2_3_7_b31

private theorem ok_root_2_3_8 : run_root_2_3 T5_8 suffix2258 = some suffix2259 := by decide +kernel

private theorem ok_root_2_3_9 : run_root_2_3 T5_9 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_3_10 : run_root_2_3 T5_10 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_3_11 : run_root_2_3 T5_11 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_3 : run_root_2 T4_3 suffix27 = some suffix2259 := by
  have h12 : allH [] run_root_2_3 suffix2259 = some suffix2259 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_4.v).add v.v) T1_7 T2_4 T3_2 T4_4 v

private theorem ok_root_2_4_0 : run_root_2_4 T5_0 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_4_1 : run_root_2_4 T5_1 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_4_2 : run_root_2_4 T5_2 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_4_3 : run_root_2_4 T5_3 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_4_4 : run_root_2_4 T5_4 suffix2259 = some suffix2259 := by decide +kernel

private theorem ok_root_2_4_5 : run_root_2_4 T5_5 suffix2259 = some suffix2260 := by decide +kernel

private theorem ok_root_2_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.l suffix2261 = some suffix2261 := by decide +kernel

private theorem ok_root_2_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_6.r suffix2261 = some suffix2265 := by decide +kernel

private theorem ok_root_2_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.l suffix2265 = some suffix2265 := by decide +kernel

private theorem ok_root_2_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_6.r suffix2265 = some suffix2265 := by decide +kernel

private theorem ok_root_2_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.l suffix2265 = some suffix2271 := by decide +kernel

private theorem ok_root_2_4_6_b5_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l suffix2272 = some suffix2273 := by decide +kernel

private theorem ok_root_2_4_6_b5_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r suffix2273 = some suffix2304 := by decide +kernel

private theorem ok_root_2_4_6_b5_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l suffix2304 = some suffix2304 := by decide +kernel

private theorem ok_root_2_4_6_b5_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r suffix2304 = some suffix2305 := by decide +kernel

private theorem ok_root_2_4_6_b5_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l suffix2305 = some suffix2338 := by decide +kernel

private theorem ok_root_2_4_6_b5_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r suffix2338 = some suffix2371 := by decide +kernel

private theorem ok_root_2_4_6_b5_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l suffix2371 = some suffix2372 := by decide +kernel

private theorem ok_root_2_4_6_b5_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r suffix2372 = some suffix2373 := by decide +kernel

private theorem ok_root_2_4_6_b5_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l suffix2373 = some suffix2374 := by decide +kernel

private theorem ok_root_2_4_6_b5_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r suffix2374 = some suffix2375 := by decide +kernel

private theorem ok_root_2_4_6_b5_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l suffix2375 = some suffix2375 := by decide +kernel

private theorem ok_root_2_4_6_b5_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r suffix2375 = some suffix2376 := by decide +kernel

private theorem ok_root_2_4_6_b5_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l suffix2376 = some suffix2399 := by decide +kernel

private theorem ok_root_2_4_6_b5_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r suffix2399 = some suffix2432 := by decide +kernel

private theorem ok_root_2_4_6_b5_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l suffix2432 = some suffix2433 := by decide +kernel

private theorem ok_root_2_4_6_b5_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r suffix2433 = some suffix2434 := by decide +kernel

private theorem ok_root_2_4_6_b5_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.l suffix2434 = some suffix2435 := by decide +kernel

private theorem ok_root_2_4_6_b5_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_6.r.r suffix2435 = some suffix2436 := by decide +kernel

private theorem ok_root_2_4_6_b5_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.l suffix2436 = some suffix2436 := by decide +kernel

private theorem ok_root_2_4_6_b5_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_6.r.r suffix2436 = some suffix2437 := by decide +kernel

private theorem ok_root_2_4_6_b5_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.l suffix2437 = some suffix2460 := by decide +kernel

private theorem ok_root_2_4_6_b5_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_6.r.r suffix2460 = some suffix2493 := by decide +kernel

private theorem ok_root_2_4_6_b5_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.l suffix2493 = some suffix2494 := by decide +kernel

private theorem ok_root_2_4_6_b5_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_6.r.r suffix2494 = some suffix2495 := by decide +kernel

private theorem ok_root_2_4_6_b5_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.l suffix2495 = some suffix2496 := by decide +kernel

private theorem ok_root_2_4_6_b5_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_6.r.r suffix2496 = some suffix2497 := by decide +kernel

private theorem ok_root_2_4_6_b5_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.l suffix2497 = some suffix2497 := by decide +kernel

private theorem ok_root_2_4_6_b5_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_6.r.r suffix2497 = some suffix2498 := by decide +kernel

private theorem ok_root_2_4_6_b5_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.l suffix2498 = some suffix2518 := by decide +kernel

private theorem ok_root_2_4_6_b5_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_6.r.r suffix2518 = some suffix2551 := by decide +kernel

private theorem ok_root_2_4_6_b5_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.l suffix2551 = some suffix2552 := by decide +kernel

private theorem ok_root_2_4_6_b5_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_6.r.r suffix2552 = some suffix2553 := by decide +kernel

private theorem ok_root_2_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.r suffix2271 = some suffix2553 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_4.l T5_6.r suffix2272 = some suffix2553
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2434)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2373)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2305)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2273)
            · exact ok_root_2_4_6_b5_b0
            · exact ok_root_2_4_6_b5_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2304)
            · exact ok_root_2_4_6_b5_b2
            · exact ok_root_2_4_6_b5_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2371)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2338)
            · exact ok_root_2_4_6_b5_b4
            · exact ok_root_2_4_6_b5_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2372)
            · exact ok_root_2_4_6_b5_b6
            · exact ok_root_2_4_6_b5_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2376)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2374)
            · exact ok_root_2_4_6_b5_b8
            · exact ok_root_2_4_6_b5_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2375)
            · exact ok_root_2_4_6_b5_b10
            · exact ok_root_2_4_6_b5_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2432)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2399)
            · exact ok_root_2_4_6_b5_b12
            · exact ok_root_2_4_6_b5_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2433)
            · exact ok_root_2_4_6_b5_b14
            · exact ok_root_2_4_6_b5_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2495)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2437)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2435)
            · exact ok_root_2_4_6_b5_b16
            · exact ok_root_2_4_6_b5_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2436)
            · exact ok_root_2_4_6_b5_b18
            · exact ok_root_2_4_6_b5_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2493)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2460)
            · exact ok_root_2_4_6_b5_b20
            · exact ok_root_2_4_6_b5_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2494)
            · exact ok_root_2_4_6_b5_b22
            · exact ok_root_2_4_6_b5_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2498)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2496)
            · exact ok_root_2_4_6_b5_b24
            · exact ok_root_2_4_6_b5_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2497)
            · exact ok_root_2_4_6_b5_b26
            · exact ok_root_2_4_6_b5_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2551)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2518)
            · exact ok_root_2_4_6_b5_b28
            · exact ok_root_2_4_6_b5_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2552)
            · exact ok_root_2_4_6_b5_b30
            · exact ok_root_2_4_6_b5_b31

private theorem ok_root_2_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.l suffix2553 = some suffix2553 := by decide +kernel

private theorem ok_root_2_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_6.r suffix2553 = some suffix2556 := by decide +kernel

private theorem ok_root_2_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.l suffix2556 = some suffix2556 := by decide +kernel

private theorem ok_root_2_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_6.r suffix2556 = some suffix2556 := by decide +kernel

private theorem ok_root_2_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.l suffix2556 = some suffix2556 := by decide +kernel

private theorem ok_root_2_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_6.r suffix2556 = some suffix2556 := by decide +kernel

private theorem ok_root_2_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.l suffix2556 = some suffix2557 := by decide +kernel

private theorem ok_root_2_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_6.r suffix2557 = some suffix2566 := by decide +kernel

private theorem ok_root_2_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.l suffix2566 = some suffix2566 := by decide +kernel

private theorem ok_root_2_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_6.r suffix2566 = some suffix2566 := by decide +kernel

private theorem ok_root_2_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.l suffix2566 = some suffix2566 := by decide +kernel

private theorem ok_root_2_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_6.r suffix2566 = some suffix2567 := by decide +kernel

private theorem ok_root_2_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.l suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_2_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_6.r suffix2567 = some suffix2567 := by decide +kernel

private theorem ok_root_2_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.l suffix2567 = some suffix2568 := by decide +kernel

private theorem ok_root_2_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_6.r suffix2568 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.l suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_6.r suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.l suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_6.r suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.l suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_6.r suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.l suffix2578 = some suffix2578 := by decide +kernel

private theorem ok_root_2_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_6.r suffix2578 = some suffix2583 := by decide +kernel

private theorem ok_root_2_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.l suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_2_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_6.r suffix2583 = some suffix2583 := by decide +kernel

private theorem ok_root_2_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_4.v).add T5_6.v) T1_7 T2_4 T3_2 T4_4 T5_6 suffix2260 = some suffix2583 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_4 T5_6 suffix2261 = some suffix2583
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2261)
            · exact ok_root_2_4_6_b0
            · exact ok_root_2_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2265)
            · exact ok_root_2_4_6_b2
            · exact ok_root_2_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2271)
            · exact ok_root_2_4_6_b4
            · exact ok_root_2_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2553)
            · exact ok_root_2_4_6_b6
            · exact ok_root_2_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_2_4_6_b8
            · exact ok_root_2_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2556)
            · exact ok_root_2_4_6_b10
            · exact ok_root_2_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2557)
            · exact ok_root_2_4_6_b12
            · exact ok_root_2_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_4_6_b14
            · exact ok_root_2_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2566)
            · exact ok_root_2_4_6_b16
            · exact ok_root_2_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2567)
            · exact ok_root_2_4_6_b18
            · exact ok_root_2_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2568)
            · exact ok_root_2_4_6_b20
            · exact ok_root_2_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b22
            · exact ok_root_2_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b24
            · exact ok_root_2_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b26
            · exact ok_root_2_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2578)
            · exact ok_root_2_4_6_b28
            · exact ok_root_2_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2583)
            · exact ok_root_2_4_6_b30
            · exact ok_root_2_4_6_b31

private theorem ok_root_2_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.l suffix2584 = some suffix2585 := by decide +kernel

private theorem ok_root_2_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.l T5_7.r suffix2585 = some suffix2586 := by decide +kernel

private theorem ok_root_2_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.l suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.l T4_4.r T5_7.r suffix2586 = some suffix2586 := by decide +kernel

private theorem ok_root_2_4_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2587 = some suffix2620 := by decide +kernel

private theorem ok_root_2_4_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2620 = some suffix2621 := by decide +kernel

private theorem ok_root_2_4_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2621 = some suffix2622 := by decide +kernel

private theorem ok_root_2_4_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2622 = some suffix2623 := by decide +kernel

private theorem ok_root_2_4_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2623 = some suffix2656 := by decide +kernel

private theorem ok_root_2_4_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2656 = some suffix2689 := by decide +kernel

private theorem ok_root_2_4_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2689 = some suffix2722 := by decide +kernel

private theorem ok_root_2_4_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix2722 = some suffix2755 := by decide +kernel

private theorem ok_root_2_4_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix2755 = some suffix2756 := by decide +kernel

private theorem ok_root_2_4_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix2756 = some suffix2757 := by decide +kernel

private theorem ok_root_2_4_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix2757 = some suffix2758 := by decide +kernel

private theorem ok_root_2_4_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix2758 = some suffix2759 := by decide +kernel

private theorem ok_root_2_4_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix2759 = some suffix2792 := by decide +kernel

private theorem ok_root_2_4_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix2792 = some suffix2793 := by decide +kernel

private theorem ok_root_2_4_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix2793 = some suffix2794 := by decide +kernel

private theorem ok_root_2_4_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix2794 = some suffix2795 := by decide +kernel

private theorem ok_root_2_4_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.l suffix2795 = some suffix2796 := by decide +kernel

private theorem ok_root_2_4_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.l T5_7.l.r suffix2796 = some suffix2797 := by decide +kernel

private theorem ok_root_2_4_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.l suffix2797 = some suffix2798 := by decide +kernel

private theorem ok_root_2_4_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.l T4_4.l.r T5_7.l.r suffix2798 = some suffix2799 := by decide +kernel

private theorem ok_root_2_4_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.l suffix2799 = some suffix2832 := by decide +kernel

private theorem ok_root_2_4_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.l T5_7.l.r suffix2832 = some suffix2833 := by decide +kernel

private theorem ok_root_2_4_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.l suffix2833 = some suffix2834 := by decide +kernel

private theorem ok_root_2_4_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_2.r.r T4_4.l.r T5_7.l.r suffix2834 = some suffix2835 := by decide +kernel

private theorem ok_root_2_4_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.l suffix2835 = some suffix2836 := by decide +kernel

private theorem ok_root_2_4_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.l T5_7.l.r suffix2836 = some suffix2837 := by decide +kernel

private theorem ok_root_2_4_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.l suffix2837 = some suffix2838 := by decide +kernel

private theorem ok_root_2_4_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.l T4_4.l.r T5_7.l.r suffix2838 = some suffix2839 := by decide +kernel

private theorem ok_root_2_4_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.l suffix2839 = some suffix2872 := by decide +kernel

private theorem ok_root_2_4_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.l T5_7.l.r suffix2872 = some suffix2873 := by decide +kernel

private theorem ok_root_2_4_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.l suffix2873 = some suffix2874 := by decide +kernel

private theorem ok_root_2_4_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_2.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_2.r.r T4_4.l.r T5_7.l.r suffix2874 = some suffix2875 := by decide +kernel

private theorem ok_root_2_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.l suffix2586 = some suffix2875 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.l suffix2587 = some suffix2875
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2795)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2623)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2621)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2620)
            · exact ok_root_2_4_7_b4_b0
            · exact ok_root_2_4_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2622)
            · exact ok_root_2_4_7_b4_b2
            · exact ok_root_2_4_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2689)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2656)
            · exact ok_root_2_4_7_b4_b4
            · exact ok_root_2_4_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2722)
            · exact ok_root_2_4_7_b4_b6
            · exact ok_root_2_4_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2759)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2757)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2756)
            · exact ok_root_2_4_7_b4_b8
            · exact ok_root_2_4_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2758)
            · exact ok_root_2_4_7_b4_b10
            · exact ok_root_2_4_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2793)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2792)
            · exact ok_root_2_4_7_b4_b12
            · exact ok_root_2_4_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2794)
            · exact ok_root_2_4_7_b4_b14
            · exact ok_root_2_4_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2835)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2799)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2797)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2796)
            · exact ok_root_2_4_7_b4_b16
            · exact ok_root_2_4_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2798)
            · exact ok_root_2_4_7_b4_b18
            · exact ok_root_2_4_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2833)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2832)
            · exact ok_root_2_4_7_b4_b20
            · exact ok_root_2_4_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2834)
            · exact ok_root_2_4_7_b4_b22
            · exact ok_root_2_4_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2839)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2837)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2836)
            · exact ok_root_2_4_7_b4_b24
            · exact ok_root_2_4_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2838)
            · exact ok_root_2_4_7_b4_b26
            · exact ok_root_2_4_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2873)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2872)
            · exact ok_root_2_4_7_b4_b28
            · exact ok_root_2_4_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2874)
            · exact ok_root_2_4_7_b4_b30
            · exact ok_root_2_4_7_b4_b31

private theorem ok_root_2_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.l T5_7.r suffix2875 = some suffix2889 := by decide +kernel

private theorem ok_root_2_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.l suffix2889 = some suffix2900 := by decide +kernel

private theorem ok_root_2_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_2.r T4_4.r T5_7.r suffix2900 = some suffix2901 := by decide +kernel

private theorem ok_root_2_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.l suffix2901 = some suffix2901 := by decide +kernel

private theorem ok_root_2_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.l T5_7.r suffix2901 = some suffix2901 := by decide +kernel

private theorem ok_root_2_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.l suffix2901 = some suffix2901 := by decide +kernel

private theorem ok_root_2_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.l T4_4.r T5_7.r suffix2901 = some suffix2901 := by decide +kernel

private theorem ok_root_2_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.l suffix2901 = some suffix2912 := by decide +kernel

private theorem ok_root_2_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.l T5_7.r suffix2912 = some suffix2913 := by decide +kernel

private theorem ok_root_2_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.l suffix2913 = some suffix2914 := by decide +kernel

private theorem ok_root_2_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_2.r T4_4.r T5_7.r suffix2914 = some suffix2915 := by decide +kernel

private theorem ok_root_2_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.l suffix2915 = some suffix2916 := by decide +kernel

private theorem ok_root_2_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.l T5_7.r suffix2916 = some suffix2916 := by decide +kernel

private theorem ok_root_2_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.l suffix2916 = some suffix2916 := by decide +kernel

private theorem ok_root_2_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.l T4_4.r T5_7.r suffix2916 = some suffix2916 := by decide +kernel

private theorem ok_root_2_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.l suffix2916 = some suffix2930 := by decide +kernel

private theorem ok_root_2_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.l T5_7.r suffix2930 = some suffix2931 := by decide +kernel

private theorem ok_root_2_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.l suffix2931 = some suffix2932 := by decide +kernel

private theorem ok_root_2_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_2.r T4_4.r T5_7.r suffix2932 = some suffix2933 := by decide +kernel

private theorem ok_root_2_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_7.l suffix2933 = some suffix2933 := by decide +kernel

private theorem ok_root_2_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_4.l T5_7.r suffix2933 = some suffix2933 := by decide +kernel

private theorem ok_root_2_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_7.l suffix2933 = some suffix2933 := by decide +kernel

private theorem ok_root_2_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.l T4_4.r T5_7.r suffix2933 = some suffix2933 := by decide +kernel

private theorem ok_root_2_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_7.l suffix2933 = some suffix2934 := by decide +kernel

private theorem ok_root_2_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_4.l T5_7.r suffix2934 = some suffix2935 := by decide +kernel

private theorem ok_root_2_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_7.l suffix2935 = some suffix2936 := by decide +kernel

private theorem ok_root_2_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_2.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_2.r T4_4.r T5_7.r suffix2936 = some suffix2937 := by decide +kernel

private theorem ok_root_2_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_2.v).add T4_4.v).add T5_7.v) T1_7 T2_4 T3_2 T4_4 T5_7 suffix2583 = some suffix2937 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_2 T4_4 T5_7 suffix2584 = some suffix2937
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2915)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2585)
            · exact ok_root_2_4_7_b0
            · exact ok_root_2_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2586)
            · exact ok_root_2_4_7_b2
            · exact ok_root_2_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2889)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2875)
            · exact ok_root_2_4_7_b4
            · exact ok_root_2_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2900)
            · exact ok_root_2_4_7_b6
            · exact ok_root_2_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_2_4_7_b8
            · exact ok_root_2_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2901)
            · exact ok_root_2_4_7_b10
            · exact ok_root_2_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2912)
            · exact ok_root_2_4_7_b12
            · exact ok_root_2_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2914)
            · exact ok_root_2_4_7_b14
            · exact ok_root_2_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
            · exact ok_root_2_4_7_b16
            · exact ok_root_2_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2916)
            · exact ok_root_2_4_7_b18
            · exact ok_root_2_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2931)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2930)
            · exact ok_root_2_4_7_b20
            · exact ok_root_2_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2932)
            · exact ok_root_2_4_7_b22
            · exact ok_root_2_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_2_4_7_b24
            · exact ok_root_2_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2933)
            · exact ok_root_2_4_7_b26
            · exact ok_root_2_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2935)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2934)
            · exact ok_root_2_4_7_b28
            · exact ok_root_2_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2936)
            · exact ok_root_2_4_7_b30
            · exact ok_root_2_4_7_b31

private theorem ok_root_2_4_8 : run_root_2_4 T5_8 suffix2937 = some suffix2940 := by decide +kernel

private theorem ok_root_2_4_9 : run_root_2_4 T5_9 suffix2940 = some suffix2940 := by decide +kernel

private theorem ok_root_2_4_10 : run_root_2_4 T5_10 suffix2940 = some suffix2940 := by decide +kernel

private theorem ok_root_2_4_11 : run_root_2_4 T5_11 suffix2940 = some suffix2940 := by decide +kernel

private theorem ok_root_2_4 : run_root_2 T4_4 suffix2259 = some suffix2940 := by
  have h12 : allH [] run_root_2_4 suffix2940 = some suffix2940 := rfl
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

private theorem ok_root_2_5 : run_root_2 T4_5 suffix2940 = some suffix2943 := by decide +kernel

private theorem ok_root_2_6 : run_root_2 T4_6 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2_7 : run_root_2 T4_7 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2_8 : run_root_2 T4_8 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2_9 : run_root_2 T4_9 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2_10 : run_root_2 T4_10 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2_11 : run_root_2 T4_11 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_2 : run_root T3_2 suffix14 = some suffix2943 := by
  have h12 : allH [] run_root_2 suffix2943 = some suffix2943 := rfl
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
  top5L cfg t2cfg (leafLH labs2 labT2 408) ((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add v.v) T1_7 T2_4 T3_3 v L5

private theorem ok_root_3_0 : run_root_3 T4_0 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_3_1 : run_root_3 T4_1 suffix2943 = some suffix2943 := by decide +kernel

private theorem ok_root_3_2 : run_root_3 T4_2 suffix2943 = some suffix2947 := by decide +kernel

private noncomputable def run_root_3_3 (v : CT) : List ℕ → Option (List ℕ) :=
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_3.v).add v.v) T1_7 T2_4 T3_3 T4_3 v

private theorem ok_root_3_3_0 : run_root_3_3 T5_0 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_3_3_1 : run_root_3_3 T5_1 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_3_3_2 : run_root_3_3 T5_2 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_3_3_3 : run_root_3_3 T5_3 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_3_3_4 : run_root_3_3 T5_4 suffix2947 = some suffix2947 := by decide +kernel

private theorem ok_root_3_3_5 : run_root_3_3 T5_5 suffix2947 = some suffix2950 := by decide +kernel

private theorem ok_root_3_3_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.l T4_3.l T5_6.l suffix2951 = some suffix2964 := by decide +kernel

private theorem ok_root_3_3_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.l T4_3.l T5_6.r suffix2964 = some suffix3088 := by decide +kernel

private theorem ok_root_3_3_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.l T4_3.r T5_6.l suffix3088 = some suffix3238 := by decide +kernel

private theorem ok_root_3_3_6_b3_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix3239 = some suffix3272 := by decide +kernel

private theorem ok_root_3_3_6_b3_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix3272 = some suffix3305 := by decide +kernel

private theorem ok_root_3_3_6_b3_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix3305 = some suffix3338 := by decide +kernel

private theorem ok_root_3_3_6_b3_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix3338 = some suffix3371 := by decide +kernel

private theorem ok_root_3_3_6_b3_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix3371 = some suffix3392 := by decide +kernel

private theorem ok_root_3_3_6_b3_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix3392 = some suffix3417 := by decide +kernel

private theorem ok_root_3_3_6_b3_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix3417 = some suffix3448 := by decide +kernel

private theorem ok_root_3_3_6_b3_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix3448 = some suffix3481 := by decide +kernel

private theorem ok_root_3_3_6_b3_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix3481 = some suffix3514 := by decide +kernel

private theorem ok_root_3_3_6_b3_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix3514 = some suffix3547 := by decide +kernel

private theorem ok_root_3_3_6_b3_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix3547 = some suffix3580 := by decide +kernel

private theorem ok_root_3_3_6_b3_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix3580 = some suffix3613 := by decide +kernel

private theorem ok_root_3_3_6_b3_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix3613 = some suffix3636 := by decide +kernel

private theorem ok_root_3_3_6_b3_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix3636 = some suffix3661 := by decide +kernel

private theorem ok_root_3_3_6_b3_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix3661 = some suffix3694 := by decide +kernel

private theorem ok_root_3_3_6_b3_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix3694 = some suffix3727 := by decide +kernel

private theorem ok_root_3_3_6_b3_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.l suffix3727 = some suffix3756 := by decide +kernel

private theorem ok_root_3_3_6_b3_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.l T5_6.r.r suffix3756 = some suffix3789 := by decide +kernel

private theorem ok_root_3_3_6_b3_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.l suffix3789 = some suffix3820 := by decide +kernel

private theorem ok_root_3_3_6_b3_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.r T5_6.r.r suffix3820 = some suffix3853 := by decide +kernel

private theorem ok_root_3_3_6_b3_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.l suffix3853 = some suffix3858 := by decide +kernel

private theorem ok_root_3_3_6_b3_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.l T5_6.r.r suffix3858 = some suffix3859 := by decide +kernel

private theorem ok_root_3_3_6_b3_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.l suffix3859 = some suffix3870 := by decide +kernel

private theorem ok_root_3_3_6_b3_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.r T5_6.r.r suffix3870 = some suffix3899 := by decide +kernel

private theorem ok_root_3_3_6_b3_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.l suffix3899 = some suffix3932 := by decide +kernel

private theorem ok_root_3_3_6_b3_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.l T5_6.r.r suffix3932 = some suffix3965 := by decide +kernel

private theorem ok_root_3_3_6_b3_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.l suffix3965 = some suffix3998 := by decide +kernel

private theorem ok_root_3_3_6_b3_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.r T5_6.r.r suffix3998 = some suffix4031 := by decide +kernel

private theorem ok_root_3_3_6_b3_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.l suffix4031 = some suffix4048 := by decide +kernel

private theorem ok_root_3_3_6_b3_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.l T5_6.r.r suffix4048 = some suffix4073 := by decide +kernel

private theorem ok_root_3_3_6_b3_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.l suffix4073 = some suffix4104 := by decide +kernel

private theorem ok_root_3_3_6_b3_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.r T5_6.r.r suffix4104 = some suffix4137 := by decide +kernel

private theorem ok_root_3_3_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.l T4_3.r T5_6.r suffix3238 = some suffix4137 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.l T4_3.r T5_6.r suffix3239 = some suffix4137
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3727)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3481)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3371)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3305)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3272)
            · exact ok_root_3_3_6_b3_b0
            · exact ok_root_3_3_6_b3_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3338)
            · exact ok_root_3_3_6_b3_b2
            · exact ok_root_3_3_6_b3_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3417)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3392)
            · exact ok_root_3_3_6_b3_b4
            · exact ok_root_3_3_6_b3_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3448)
            · exact ok_root_3_3_6_b3_b6
            · exact ok_root_3_3_6_b3_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3613)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3547)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3514)
            · exact ok_root_3_3_6_b3_b8
            · exact ok_root_3_3_6_b3_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3580)
            · exact ok_root_3_3_6_b3_b10
            · exact ok_root_3_3_6_b3_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3661)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3636)
            · exact ok_root_3_3_6_b3_b12
            · exact ok_root_3_3_6_b3_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3694)
            · exact ok_root_3_3_6_b3_b14
            · exact ok_root_3_3_6_b3_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3899)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3853)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3789)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3756)
            · exact ok_root_3_3_6_b3_b16
            · exact ok_root_3_3_6_b3_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3820)
            · exact ok_root_3_3_6_b3_b18
            · exact ok_root_3_3_6_b3_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3859)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3858)
            · exact ok_root_3_3_6_b3_b20
            · exact ok_root_3_3_6_b3_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3870)
            · exact ok_root_3_3_6_b3_b22
            · exact ok_root_3_3_6_b3_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4031)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3965)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3932)
            · exact ok_root_3_3_6_b3_b24
            · exact ok_root_3_3_6_b3_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3998)
            · exact ok_root_3_3_6_b3_b26
            · exact ok_root_3_3_6_b3_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4073)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4048)
            · exact ok_root_3_3_6_b3_b28
            · exact ok_root_3_3_6_b3_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4104)
            · exact ok_root_3_3_6_b3_b30
            · exact ok_root_3_3_6_b3_b31

private theorem ok_root_3_3_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.r T4_3.l T5_6.l suffix4137 = some suffix4137 := by decide +kernel

private theorem ok_root_3_3_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.r T4_3.l T5_6.r suffix4137 = some suffix4138 := by decide +kernel

private theorem ok_root_3_3_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.r T4_3.r T5_6.l suffix4138 = some suffix4142 := by decide +kernel

private theorem ok_root_3_3_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.r T4_3.r T5_6.r suffix4142 = some suffix4185 := by decide +kernel

private theorem ok_root_3_3_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.l T4_3.l T5_6.l suffix4185 = some suffix4188 := by decide +kernel

private theorem ok_root_3_3_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.l T4_3.l T5_6.r suffix4188 = some suffix4197 := by decide +kernel

private theorem ok_root_3_3_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.l T4_3.r T5_6.l suffix4197 = some suffix4206 := by decide +kernel

private theorem ok_root_3_3_6_b11_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_3.r.l T5_6.r.l suffix4207 = some suffix4221 := by decide +kernel

private theorem ok_root_3_3_6_b11_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_3.r.l T5_6.r.r suffix4221 = some suffix4222 := by decide +kernel

private theorem ok_root_3_3_6_b11_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_3.r.r T5_6.r.l suffix4222 = some suffix4245 := by decide +kernel

private theorem ok_root_3_3_6_b11_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_3.r.r T5_6.r.r suffix4245 = some suffix4278 := by decide +kernel

private theorem ok_root_3_3_6_b11_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_3.r.l T5_6.r.l suffix4278 = some suffix4283 := by decide +kernel

private theorem ok_root_3_3_6_b11_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_3.r.l T5_6.r.r suffix4283 = some suffix4284 := by decide +kernel

private theorem ok_root_3_3_6_b11_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_3.r.r T5_6.r.l suffix4284 = some suffix4308 := by decide +kernel

private theorem ok_root_3_3_6_b11_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_3.r.r T5_6.r.r suffix4308 = some suffix4341 := by decide +kernel

private theorem ok_root_3_3_6_b11_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_3.r.l T5_6.r.l suffix4341 = some suffix4341 := by decide +kernel

private theorem ok_root_3_3_6_b11_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_3.r.l T5_6.r.r suffix4341 = some suffix4342 := by decide +kernel

private theorem ok_root_3_3_6_b11_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_3.r.r T5_6.r.l suffix4342 = some suffix4343 := by decide +kernel

private theorem ok_root_3_3_6_b11_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_3.r.r T5_6.r.r suffix4343 = some suffix4344 := by decide +kernel

private theorem ok_root_3_3_6_b11_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_3.r.l T5_6.r.l suffix4344 = some suffix4344 := by decide +kernel

private theorem ok_root_3_3_6_b11_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_3.r.l T5_6.r.r suffix4344 = some suffix4345 := by decide +kernel

private theorem ok_root_3_3_6_b11_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_3.r.r T5_6.r.l suffix4345 = some suffix4346 := by decide +kernel

private theorem ok_root_3_3_6_b11_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_3.r.r T5_6.r.r suffix4346 = some suffix4347 := by decide +kernel

private theorem ok_root_3_3_6_b11_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_3.r.l T5_6.r.l suffix4347 = some suffix4366 := by decide +kernel

private theorem ok_root_3_3_6_b11_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_3.r.l T5_6.r.r suffix4366 = some suffix4391 := by decide +kernel

private theorem ok_root_3_3_6_b11_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_3.r.r T5_6.r.l suffix4391 = some suffix4418 := by decide +kernel

private theorem ok_root_3_3_6_b11_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_3.r.r T5_6.r.r suffix4418 = some suffix4451 := by decide +kernel

private theorem ok_root_3_3_6_b11_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_3.r.l T5_6.r.l suffix4451 = some suffix4461 := by decide +kernel

private theorem ok_root_3_3_6_b11_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_3.r.l T5_6.r.r suffix4461 = some suffix4478 := by decide +kernel

private theorem ok_root_3_3_6_b11_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_3.r.r T5_6.r.l suffix4478 = some suffix4507 := by decide +kernel

private theorem ok_root_3_3_6_b11_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_3.r.r T5_6.r.r suffix4507 = some suffix4540 := by decide +kernel

private theorem ok_root_3_3_6_b11_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_3.r.l T5_6.r.l suffix4540 = some suffix4541 := by decide +kernel

private theorem ok_root_3_3_6_b11_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_3.r.l T5_6.r.r suffix4541 = some suffix4542 := by decide +kernel

private theorem ok_root_3_3_6_b11_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_3.r.r T5_6.r.l suffix4542 = some suffix4543 := by decide +kernel

private theorem ok_root_3_3_6_b11_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_3.r.r T5_6.r.r suffix4543 = some suffix4544 := by decide +kernel

private theorem ok_root_3_3_6_b11_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_3.r.l T5_6.r.l suffix4544 = some suffix4545 := by decide +kernel

private theorem ok_root_3_3_6_b11_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_3.r.l T5_6.r.r suffix4545 = some suffix4546 := by decide +kernel

private theorem ok_root_3_3_6_b11_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_3.r.r T5_6.r.l suffix4546 = some suffix4547 := by decide +kernel

private theorem ok_root_3_3_6_b11_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_3.r.r T5_6.r.r suffix4547 = some suffix4548 := by decide +kernel

private theorem ok_root_3_3_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.l T4_3.r T5_6.r suffix4206 = some suffix4548 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.r T3_3.l T4_3.r T5_6.r suffix4207 = some suffix4548
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4347)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4278)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4221)
            · exact ok_root_3_3_6_b11_b0
            · exact ok_root_3_3_6_b11_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4245)
            · exact ok_root_3_3_6_b11_b2
            · exact ok_root_3_3_6_b11_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4284)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4283)
            · exact ok_root_3_3_6_b11_b4
            · exact ok_root_3_3_6_b11_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4308)
            · exact ok_root_3_3_6_b11_b6
            · exact ok_root_3_3_6_b11_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4342)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4341)
            · exact ok_root_3_3_6_b11_b8
            · exact ok_root_3_3_6_b11_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4343)
            · exact ok_root_3_3_6_b11_b10
            · exact ok_root_3_3_6_b11_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4345)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4344)
            · exact ok_root_3_3_6_b11_b12
            · exact ok_root_3_3_6_b11_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4346)
            · exact ok_root_3_3_6_b11_b14
            · exact ok_root_3_3_6_b11_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4540)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4451)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4391)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4366)
            · exact ok_root_3_3_6_b11_b16
            · exact ok_root_3_3_6_b11_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4418)
            · exact ok_root_3_3_6_b11_b18
            · exact ok_root_3_3_6_b11_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4478)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4461)
            · exact ok_root_3_3_6_b11_b20
            · exact ok_root_3_3_6_b11_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4507)
            · exact ok_root_3_3_6_b11_b22
            · exact ok_root_3_3_6_b11_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4544)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4542)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4541)
            · exact ok_root_3_3_6_b11_b24
            · exact ok_root_3_3_6_b11_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4543)
            · exact ok_root_3_3_6_b11_b26
            · exact ok_root_3_3_6_b11_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4546)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4545)
            · exact ok_root_3_3_6_b11_b28
            · exact ok_root_3_3_6_b11_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4547)
            · exact ok_root_3_3_6_b11_b30
            · exact ok_root_3_3_6_b11_b31

private theorem ok_root_3_3_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.r T4_3.l T5_6.l suffix4548 = some suffix4548 := by decide +kernel

private theorem ok_root_3_3_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.r T4_3.l T5_6.r suffix4548 = some suffix4549 := by decide +kernel

private theorem ok_root_3_3_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.r T4_3.r T5_6.l suffix4549 = some suffix4550 := by decide +kernel

private theorem ok_root_3_3_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.r T4_3.r T5_6.r suffix4550 = some suffix4598 := by decide +kernel

private theorem ok_root_3_3_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.l T4_3.l T5_6.l suffix4598 = some suffix4600 := by decide +kernel

private theorem ok_root_3_3_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.l T4_3.l T5_6.r suffix4600 = some suffix4605 := by decide +kernel

private theorem ok_root_3_3_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.l T4_3.r T5_6.l suffix4605 = some suffix4611 := by decide +kernel

private theorem ok_root_3_3_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.l T4_3.r T5_6.r suffix4611 = some suffix4753 := by decide +kernel

private theorem ok_root_3_3_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.r T4_3.l T5_6.l suffix4753 = some suffix4753 := by decide +kernel

private theorem ok_root_3_3_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.r T4_3.l T5_6.r suffix4753 = some suffix4753 := by decide +kernel

private theorem ok_root_3_3_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.r T4_3.r T5_6.l suffix4753 = some suffix4753 := by decide +kernel

private theorem ok_root_3_3_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.r T4_3.r T5_6.r suffix4753 = some suffix4755 := by decide +kernel

private theorem ok_root_3_3_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.l T4_3.l T5_6.l suffix4755 = some suffix4756 := by decide +kernel

private theorem ok_root_3_3_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.l T4_3.l T5_6.r suffix4756 = some suffix4759 := by decide +kernel

private theorem ok_root_3_3_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.l T4_3.r T5_6.l suffix4759 = some suffix4763 := by decide +kernel

private theorem ok_root_3_3_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.l T4_3.r T5_6.r suffix4763 = some suffix4885 := by decide +kernel

private theorem ok_root_3_3_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.r T4_3.l T5_6.l suffix4885 = some suffix4885 := by decide +kernel

private theorem ok_root_3_3_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.r T4_3.l T5_6.r suffix4885 = some suffix4886 := by decide +kernel

private theorem ok_root_3_3_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.r T4_3.r T5_6.l suffix4886 = some suffix4887 := by decide +kernel

private theorem ok_root_3_3_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.r T4_3.r T5_6.r suffix4887 = some suffix4907 := by decide +kernel

private theorem ok_root_3_3_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_3.v).add T5_6.v) T1_7 T2_4 T3_3 T4_3 T5_6 suffix2950 = some suffix4907 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_3 T4_3 T5_6 suffix2951 = some suffix4907
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4598)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4185)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3088)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix2964)
            · exact ok_root_3_3_6_b0
            · exact ok_root_3_3_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix3238)
            · exact ok_root_3_3_6_b2
            · exact ok_root_3_3_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4138)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4137)
            · exact ok_root_3_3_6_b4
            · exact ok_root_3_3_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4142)
            · exact ok_root_3_3_6_b6
            · exact ok_root_3_3_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4548)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4197)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4188)
            · exact ok_root_3_3_6_b8
            · exact ok_root_3_3_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4206)
            · exact ok_root_3_3_6_b10
            · exact ok_root_3_3_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4549)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4548)
            · exact ok_root_3_3_6_b12
            · exact ok_root_3_3_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4550)
            · exact ok_root_3_3_6_b14
            · exact ok_root_3_3_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4755)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4605)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4600)
            · exact ok_root_3_3_6_b16
            · exact ok_root_3_3_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4611)
            · exact ok_root_3_3_6_b18
            · exact ok_root_3_3_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
            · exact ok_root_3_3_6_b20
            · exact ok_root_3_3_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4753)
            · exact ok_root_3_3_6_b22
            · exact ok_root_3_3_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4759)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4756)
            · exact ok_root_3_3_6_b24
            · exact ok_root_3_3_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4763)
            · exact ok_root_3_3_6_b26
            · exact ok_root_3_3_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4886)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4885)
            · exact ok_root_3_3_6_b28
            · exact ok_root_3_3_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4887)
            · exact ok_root_3_3_6_b30
            · exact ok_root_3_3_6_b31

private theorem ok_root_3_3_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.l T4_3.l T5_7.l suffix4908 = some suffix4913 := by decide +kernel

private theorem ok_root_3_3_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.l T4_3.l T5_7.r suffix4913 = some suffix4913 := by decide +kernel

private theorem ok_root_3_3_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.l T5_7.l.l suffix4914 = some suffix4947 := by decide +kernel

private theorem ok_root_3_3_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.l T5_7.l.r suffix4947 = some suffix4948 := by decide +kernel

private theorem ok_root_3_3_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.r T5_7.l.l suffix4948 = some suffix4981 := by decide +kernel

private theorem ok_root_3_3_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_3.r.r T5_7.l.r suffix4981 = some suffix4982 := by decide +kernel

private theorem ok_root_3_3_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.l T5_7.l.l suffix4982 = some suffix4983 := by decide +kernel

private theorem ok_root_3_3_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.l T5_7.l.r suffix4983 = some suffix4984 := by decide +kernel

private theorem ok_root_3_3_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.r T5_7.l.l suffix4984 = some suffix5017 := by decide +kernel

private theorem ok_root_3_3_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_3.r.r T5_7.l.r suffix5017 = some suffix5018 := by decide +kernel

private theorem ok_root_3_3_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.l T5_7.l.l suffix5018 = some suffix5047 := by decide +kernel

private theorem ok_root_3_3_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.l T5_7.l.r suffix5047 = some suffix5048 := by decide +kernel

private theorem ok_root_3_3_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.r T5_7.l.l suffix5048 = some suffix5081 := by decide +kernel

private theorem ok_root_3_3_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_3.r.r T5_7.l.r suffix5081 = some suffix5082 := by decide +kernel

private theorem ok_root_3_3_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.l T5_7.l.l suffix5082 = some suffix5083 := by decide +kernel

private theorem ok_root_3_3_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.l T5_7.l.r suffix5083 = some suffix5084 := by decide +kernel

private theorem ok_root_3_3_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.r T5_7.l.l suffix5084 = some suffix5117 := by decide +kernel

private theorem ok_root_3_3_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_3.r.r T5_7.l.r suffix5117 = some suffix5118 := by decide +kernel

private theorem ok_root_3_3_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.l T5_7.l.l suffix5118 = some suffix5119 := by decide +kernel

private theorem ok_root_3_3_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.l T5_7.l.r suffix5119 = some suffix5120 := by decide +kernel

private theorem ok_root_3_3_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.r T5_7.l.l suffix5120 = some suffix5153 := by decide +kernel

private theorem ok_root_3_3_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_3.r.r T5_7.l.r suffix5153 = some suffix5154 := by decide +kernel

private theorem ok_root_3_3_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.l T5_7.l.l suffix5154 = some suffix5155 := by decide +kernel

private theorem ok_root_3_3_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.l T5_7.l.r suffix5155 = some suffix5155 := by decide +kernel

private theorem ok_root_3_3_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.r T5_7.l.l suffix5155 = some suffix5186 := by decide +kernel

private theorem ok_root_3_3_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_3.r.r T5_7.l.r suffix5186 = some suffix5187 := by decide +kernel

private theorem ok_root_3_3_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.l T5_7.l.l suffix5187 = some suffix5188 := by decide +kernel

private theorem ok_root_3_3_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.l T5_7.l.r suffix5188 = some suffix5189 := by decide +kernel

private theorem ok_root_3_3_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.r T5_7.l.l suffix5189 = some suffix5222 := by decide +kernel

private theorem ok_root_3_3_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_3.r.r T5_7.l.r suffix5222 = some suffix5223 := by decide +kernel

private theorem ok_root_3_3_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.l T5_7.l.l suffix5223 = some suffix5224 := by decide +kernel

private theorem ok_root_3_3_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.l T5_7.l.r suffix5224 = some suffix5225 := by decide +kernel

private theorem ok_root_3_3_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.r T5_7.l.l suffix5225 = some suffix5258 := by decide +kernel

private theorem ok_root_3_3_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_3.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_3.r.r T5_7.l.r suffix5258 = some suffix5259 := by decide +kernel

private theorem ok_root_3_3_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.l T4_3.r T5_7.l suffix4913 = some suffix5259 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.l T4_3.r T5_7.l suffix4914 = some suffix5259
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5118)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5018)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4982)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4948)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4947)
            · exact ok_root_3_3_7_b2_b0
            · exact ok_root_3_3_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4981)
            · exact ok_root_3_3_7_b2_b2
            · exact ok_root_3_3_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4984)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4983)
            · exact ok_root_3_3_7_b2_b4
            · exact ok_root_3_3_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5017)
            · exact ok_root_3_3_7_b2_b6
            · exact ok_root_3_3_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5082)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5048)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5047)
            · exact ok_root_3_3_7_b2_b8
            · exact ok_root_3_3_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5081)
            · exact ok_root_3_3_7_b2_b10
            · exact ok_root_3_3_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5084)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5083)
            · exact ok_root_3_3_7_b2_b12
            · exact ok_root_3_3_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5117)
            · exact ok_root_3_3_7_b2_b14
            · exact ok_root_3_3_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5187)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5154)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5120)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5119)
            · exact ok_root_3_3_7_b2_b16
            · exact ok_root_3_3_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5153)
            · exact ok_root_3_3_7_b2_b18
            · exact ok_root_3_3_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5155)
            · exact ok_root_3_3_7_b2_b20
            · exact ok_root_3_3_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5186)
            · exact ok_root_3_3_7_b2_b22
            · exact ok_root_3_3_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5223)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5189)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5188)
            · exact ok_root_3_3_7_b2_b24
            · exact ok_root_3_3_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5222)
            · exact ok_root_3_3_7_b2_b26
            · exact ok_root_3_3_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5225)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5224)
            · exact ok_root_3_3_7_b2_b28
            · exact ok_root_3_3_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5258)
            · exact ok_root_3_3_7_b2_b30
            · exact ok_root_3_3_7_b2_b31

private theorem ok_root_3_3_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.l T4_3.r T5_7.r suffix5259 = some suffix5260 := by decide +kernel

private theorem ok_root_3_3_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.r T4_3.l T5_7.l suffix5260 = some suffix5260 := by decide +kernel

private theorem ok_root_3_3_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.r T4_3.l T5_7.r suffix5260 = some suffix5260 := by decide +kernel

private theorem ok_root_3_3_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.r T4_3.r T5_7.l suffix5260 = some suffix5273 := by decide +kernel

private theorem ok_root_3_3_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.r T4_3.r T5_7.r suffix5273 = some suffix5274 := by decide +kernel

private theorem ok_root_3_3_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.l T4_3.l T5_7.l suffix5274 = some suffix5275 := by decide +kernel

private theorem ok_root_3_3_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.l T4_3.l T5_7.r suffix5275 = some suffix5275 := by decide +kernel

private theorem ok_root_3_3_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.l T4_3.r T5_7.l suffix5275 = some suffix5390 := by decide +kernel

private theorem ok_root_3_3_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.l T4_3.r T5_7.r suffix5390 = some suffix5391 := by decide +kernel

private theorem ok_root_3_3_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.r T4_3.l T5_7.l suffix5391 = some suffix5392 := by decide +kernel

private theorem ok_root_3_3_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.r T4_3.l T5_7.r suffix5392 = some suffix5392 := by decide +kernel

private theorem ok_root_3_3_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.r T4_3.r T5_7.l suffix5392 = some suffix5405 := by decide +kernel

private theorem ok_root_3_3_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.r T4_3.r T5_7.r suffix5405 = some suffix5406 := by decide +kernel

private theorem ok_root_3_3_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.l T4_3.l T5_7.l suffix5406 = some suffix5407 := by decide +kernel

private theorem ok_root_3_3_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.l T4_3.l T5_7.r suffix5407 = some suffix5407 := by decide +kernel

private theorem ok_root_3_3_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.l T4_3.r T5_7.l suffix5407 = some suffix5423 := by decide +kernel

private theorem ok_root_3_3_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.l T4_3.r T5_7.r suffix5423 = some suffix5424 := by decide +kernel

private theorem ok_root_3_3_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.r T4_3.l T5_7.l suffix5424 = some suffix5424 := by decide +kernel

private theorem ok_root_3_3_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.r T4_3.l T5_7.r suffix5424 = some suffix5424 := by decide +kernel

private theorem ok_root_3_3_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.r T4_3.r T5_7.l suffix5424 = some suffix5427 := by decide +kernel

private theorem ok_root_3_3_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.r T4_3.r T5_7.r suffix5427 = some suffix5427 := by decide +kernel

private theorem ok_root_3_3_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.l T4_3.l T5_7.l suffix5427 = some suffix5428 := by decide +kernel

private theorem ok_root_3_3_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_3.l T5_7.r suffix5428 = some suffix5428 := by decide +kernel

private theorem ok_root_3_3_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.l T4_3.r T5_7.l suffix5428 = some suffix5445 := by decide +kernel

private theorem ok_root_3_3_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_3.r T5_7.r suffix5445 = some suffix5446 := by decide +kernel

private theorem ok_root_3_3_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_3.l T5_7.l suffix5446 = some suffix5446 := by decide +kernel

private theorem ok_root_3_3_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_3.l T5_7.r suffix5446 = some suffix5446 := by decide +kernel

private theorem ok_root_3_3_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_3.r T5_7.l suffix5446 = some suffix5454 := by decide +kernel

private theorem ok_root_3_3_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_3.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_3.r T5_7.r suffix5454 = some suffix5455 := by decide +kernel

private theorem ok_root_3_3_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_3.v).add T5_7.v) T1_7 T2_4 T3_3 T4_3 T5_7 suffix4907 = some suffix5455 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_3 T4_3 T5_7 suffix4908 = some suffix5455
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5406)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5274)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix4913)
            · exact ok_root_3_3_7_b0
            · exact ok_root_3_3_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5259)
            · exact ok_root_3_3_7_b2
            · exact ok_root_3_3_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5260)
            · exact ok_root_3_3_7_b4
            · exact ok_root_3_3_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5273)
            · exact ok_root_3_3_7_b6
            · exact ok_root_3_3_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5391)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5275)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5275)
            · exact ok_root_3_3_7_b8
            · exact ok_root_3_3_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5390)
            · exact ok_root_3_3_7_b10
            · exact ok_root_3_3_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5392)
            · exact ok_root_3_3_7_b12
            · exact ok_root_3_3_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5405)
            · exact ok_root_3_3_7_b14
            · exact ok_root_3_3_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5407)
            · exact ok_root_3_3_7_b16
            · exact ok_root_3_3_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5423)
            · exact ok_root_3_3_7_b18
            · exact ok_root_3_3_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5424)
            · exact ok_root_3_3_7_b20
            · exact ok_root_3_3_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5427)
            · exact ok_root_3_3_7_b22
            · exact ok_root_3_3_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5428)
            · exact ok_root_3_3_7_b24
            · exact ok_root_3_3_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5445)
            · exact ok_root_3_3_7_b26
            · exact ok_root_3_3_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5446)
            · exact ok_root_3_3_7_b28
            · exact ok_root_3_3_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5454)
            · exact ok_root_3_3_7_b30
            · exact ok_root_3_3_7_b31

private theorem ok_root_3_3_8 : run_root_3_3 T5_8 suffix5455 = some suffix5456 := by decide +kernel

private theorem ok_root_3_3_9 : run_root_3_3 T5_9 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_3_10 : run_root_3_3 T5_10 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_3_11 : run_root_3_3 T5_11 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_3 : run_root_3 T4_3 suffix2947 = some suffix5456 := by
  have h12 : allH [] run_root_3_3 suffix5456 = some suffix5456 := rfl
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
  binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_4.v).add v.v) T1_7 T2_4 T3_3 T4_4 v

private theorem ok_root_3_4_0 : run_root_3_4 T5_0 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_4_1 : run_root_3_4 T5_1 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_4_2 : run_root_3_4 T5_2 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_4_3 : run_root_3_4 T5_3 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_4_4 : run_root_3_4 T5_4 suffix5456 = some suffix5456 := by decide +kernel

private theorem ok_root_3_4_5 : run_root_3_4 T5_5 suffix5456 = some suffix5457 := by decide +kernel

private theorem ok_root_3_4_6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.l T4_4.l T5_6.l suffix5458 = some suffix5471 := by decide +kernel

private theorem ok_root_3_4_6_b1_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix5472 = some suffix5505 := by decide +kernel

private theorem ok_root_3_4_6_b1_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix5505 = some suffix5538 := by decide +kernel

private theorem ok_root_3_4_6_b1_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix5538 = some suffix5539 := by decide +kernel

private theorem ok_root_3_4_6_b1_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix5539 = some suffix5572 := by decide +kernel

private theorem ok_root_3_4_6_b1_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix5572 = some suffix5605 := by decide +kernel

private theorem ok_root_3_4_6_b1_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix5605 = some suffix5638 := by decide +kernel

private theorem ok_root_3_4_6_b1_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix5638 = some suffix5639 := by decide +kernel

private theorem ok_root_3_4_6_b1_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix5639 = some suffix5672 := by decide +kernel

private theorem ok_root_3_4_6_b1_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix5672 = some suffix5705 := by decide +kernel

private theorem ok_root_3_4_6_b1_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix5705 = some suffix5738 := by decide +kernel

private theorem ok_root_3_4_6_b1_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix5738 = some suffix5739 := by decide +kernel

private theorem ok_root_3_4_6_b1_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix5739 = some suffix5772 := by decide +kernel

private theorem ok_root_3_4_6_b1_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix5772 = some suffix5805 := by decide +kernel

private theorem ok_root_3_4_6_b1_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix5805 = some suffix5838 := by decide +kernel

private theorem ok_root_3_4_6_b1_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix5838 = some suffix5863 := by decide +kernel

private theorem ok_root_3_4_6_b1_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix5863 = some suffix5896 := by decide +kernel

private theorem ok_root_3_4_6_b1_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.l suffix5896 = some suffix5927 := by decide +kernel

private theorem ok_root_3_4_6_b1_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.l T5_6.r.r suffix5927 = some suffix5960 := by decide +kernel

private theorem ok_root_3_4_6_b1_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.l suffix5960 = some suffix5961 := by decide +kernel

private theorem ok_root_3_4_6_b1_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.r T5_6.r.r suffix5961 = some suffix5993 := by decide +kernel

private theorem ok_root_3_4_6_b1_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.l suffix5993 = some suffix6010 := by decide +kernel

private theorem ok_root_3_4_6_b1_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.l T5_6.r.r suffix6010 = some suffix6041 := by decide +kernel

private theorem ok_root_3_4_6_b1_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.l suffix6041 = some suffix6042 := by decide +kernel

private theorem ok_root_3_4_6_b1_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.r T5_6.r.r suffix6042 = some suffix6074 := by decide +kernel

private theorem ok_root_3_4_6_b1_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.l suffix6074 = some suffix6106 := by decide +kernel

private theorem ok_root_3_4_6_b1_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.l T5_6.r.r suffix6106 = some suffix6139 := by decide +kernel

private theorem ok_root_3_4_6_b1_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.l suffix6139 = some suffix6140 := by decide +kernel

private theorem ok_root_3_4_6_b1_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.r T5_6.r.r suffix6140 = some suffix6172 := by decide +kernel

private theorem ok_root_3_4_6_b1_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.l suffix6172 = some suffix6203 := by decide +kernel

private theorem ok_root_3_4_6_b1_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.l T5_6.r.r suffix6203 = some suffix6236 := by decide +kernel

private theorem ok_root_3_4_6_b1_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.l suffix6236 = some suffix6255 := by decide +kernel

private theorem ok_root_3_4_6_b1_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.r T5_6.r.r suffix6255 = some suffix6288 := by decide +kernel

private theorem ok_root_3_4_6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.l T4_4.l T5_6.r suffix5471 = some suffix6288 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.l T4_4.l T5_6.r suffix5472 = some suffix6288
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5896)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5672)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5572)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5538)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5505)
            · exact ok_root_3_4_6_b1_b0
            · exact ok_root_3_4_6_b1_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5539)
            · exact ok_root_3_4_6_b1_b2
            · exact ok_root_3_4_6_b1_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5638)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5605)
            · exact ok_root_3_4_6_b1_b4
            · exact ok_root_3_4_6_b1_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5639)
            · exact ok_root_3_4_6_b1_b6
            · exact ok_root_3_4_6_b1_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5772)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5738)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5705)
            · exact ok_root_3_4_6_b1_b8
            · exact ok_root_3_4_6_b1_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5739)
            · exact ok_root_3_4_6_b1_b10
            · exact ok_root_3_4_6_b1_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5838)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5805)
            · exact ok_root_3_4_6_b1_b12
            · exact ok_root_3_4_6_b1_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5863)
            · exact ok_root_3_4_6_b1_b14
            · exact ok_root_3_4_6_b1_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6074)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5993)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5960)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5927)
            · exact ok_root_3_4_6_b1_b16
            · exact ok_root_3_4_6_b1_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5961)
            · exact ok_root_3_4_6_b1_b18
            · exact ok_root_3_4_6_b1_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6041)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6010)
            · exact ok_root_3_4_6_b1_b20
            · exact ok_root_3_4_6_b1_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6042)
            · exact ok_root_3_4_6_b1_b22
            · exact ok_root_3_4_6_b1_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6172)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6139)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6106)
            · exact ok_root_3_4_6_b1_b24
            · exact ok_root_3_4_6_b1_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6140)
            · exact ok_root_3_4_6_b1_b26
            · exact ok_root_3_4_6_b1_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6236)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6203)
            · exact ok_root_3_4_6_b1_b28
            · exact ok_root_3_4_6_b1_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6255)
            · exact ok_root_3_4_6_b1_b30
            · exact ok_root_3_4_6_b1_b31

private theorem ok_root_3_4_6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.l T4_4.r T5_6.l suffix6288 = some suffix6289 := by decide +kernel

private theorem ok_root_3_4_6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.l T4_4.r T5_6.r suffix6289 = some suffix6306 := by decide +kernel

private theorem ok_root_3_4_6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.r T4_4.l T5_6.l suffix6306 = some suffix6311 := by decide +kernel

private theorem ok_root_3_4_6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.r T4_4.l T5_6.r suffix6311 = some suffix6559 := by decide +kernel

private theorem ok_root_3_4_6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.l T3_3.r T4_4.r T5_6.l suffix6559 = some suffix6560 := by decide +kernel

private theorem ok_root_3_4_6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.l T3_3.r T4_4.r T5_6.r suffix6560 = some suffix6602 := by decide +kernel

private theorem ok_root_3_4_6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.l T4_4.l T5_6.l suffix6602 = some suffix6607 := by decide +kernel

private theorem ok_root_3_4_6_b9_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix6608 = some suffix6624 := by decide +kernel

private theorem ok_root_3_4_6_b9_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix6624 = some suffix6656 := by decide +kernel

private theorem ok_root_3_4_6_b9_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix6656 = some suffix6657 := by decide +kernel

private theorem ok_root_3_4_6_b9_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix6657 = some suffix6658 := by decide +kernel

private theorem ok_root_3_4_6_b9_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix6658 = some suffix6683 := by decide +kernel

private theorem ok_root_3_4_6_b9_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix6683 = some suffix6716 := by decide +kernel

private theorem ok_root_3_4_6_b9_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix6716 = some suffix6717 := by decide +kernel

private theorem ok_root_3_4_6_b9_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix6717 = some suffix6749 := by decide +kernel

private theorem ok_root_3_4_6_b9_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix6749 = some suffix6749 := by decide +kernel

private theorem ok_root_3_4_6_b9_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix6749 = some suffix6750 := by decide +kernel

private theorem ok_root_3_4_6_b9_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix6750 = some suffix6750 := by decide +kernel

private theorem ok_root_3_4_6_b9_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix6750 = some suffix6751 := by decide +kernel

private theorem ok_root_3_4_6_b9_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix6751 = some suffix6752 := by decide +kernel

private theorem ok_root_3_4_6_b9_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix6752 = some suffix6753 := by decide +kernel

private theorem ok_root_3_4_6_b9_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix6753 = some suffix6754 := by decide +kernel

private theorem ok_root_3_4_6_b9_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix6754 = some suffix6755 := by decide +kernel

private theorem ok_root_3_4_6_b9_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.l T5_6.r.l suffix6755 = some suffix6775 := by decide +kernel

private theorem ok_root_3_4_6_b9_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.l T5_6.r.r suffix6775 = some suffix6808 := by decide +kernel

private theorem ok_root_3_4_6_b9_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.r T5_6.r.l suffix6808 = some suffix6809 := by decide +kernel

private theorem ok_root_3_4_6_b9_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.r T5_6.r.r suffix6809 = some suffix6810 := by decide +kernel

private theorem ok_root_3_4_6_b9_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.l T5_6.r.l suffix6810 = some suffix6837 := by decide +kernel

private theorem ok_root_3_4_6_b9_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.l T5_6.r.r suffix6837 = some suffix6870 := by decide +kernel

private theorem ok_root_3_4_6_b9_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.r T5_6.r.l suffix6870 = some suffix6880 := by decide +kernel

private theorem ok_root_3_4_6_b9_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.r T5_6.r.r suffix6880 = some suffix6913 := by decide +kernel

private theorem ok_root_3_4_6_b9_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.l T5_6.r.l suffix6913 = some suffix6914 := by decide +kernel

private theorem ok_root_3_4_6_b9_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.l T5_6.r.r suffix6914 = some suffix6915 := by decide +kernel

private theorem ok_root_3_4_6_b9_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.r T5_6.r.l suffix6915 = some suffix6915 := by decide +kernel

private theorem ok_root_3_4_6_b9_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.r T5_6.r.r suffix6915 = some suffix6916 := by decide +kernel

private theorem ok_root_3_4_6_b9_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.l T5_6.r.l suffix6916 = some suffix6917 := by decide +kernel

private theorem ok_root_3_4_6_b9_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.l T5_6.r.r suffix6917 = some suffix6938 := by decide +kernel

private theorem ok_root_3_4_6_b9_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.r T5_6.r.l suffix6938 = some suffix6939 := by decide +kernel

private theorem ok_root_3_4_6_b9_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_6.r.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.r T5_6.r.r suffix6939 = some suffix6940 := by decide +kernel

private theorem ok_root_3_4_6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.l T4_4.l T5_6.r suffix6607 = some suffix6940 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.r T3_3.l T4_4.l T5_6.r suffix6608 = some suffix6940
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6755)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6749)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6658)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6656)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6624)
            · exact ok_root_3_4_6_b9_b0
            · exact ok_root_3_4_6_b9_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6657)
            · exact ok_root_3_4_6_b9_b2
            · exact ok_root_3_4_6_b9_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6716)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6683)
            · exact ok_root_3_4_6_b9_b4
            · exact ok_root_3_4_6_b9_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6717)
            · exact ok_root_3_4_6_b9_b6
            · exact ok_root_3_4_6_b9_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6751)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6749)
            · exact ok_root_3_4_6_b9_b8
            · exact ok_root_3_4_6_b9_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6750)
            · exact ok_root_3_4_6_b9_b10
            · exact ok_root_3_4_6_b9_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6753)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6752)
            · exact ok_root_3_4_6_b9_b12
            · exact ok_root_3_4_6_b9_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6754)
            · exact ok_root_3_4_6_b9_b14
            · exact ok_root_3_4_6_b9_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6913)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6810)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6808)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6775)
            · exact ok_root_3_4_6_b9_b16
            · exact ok_root_3_4_6_b9_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6809)
            · exact ok_root_3_4_6_b9_b18
            · exact ok_root_3_4_6_b9_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6870)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6837)
            · exact ok_root_3_4_6_b9_b20
            · exact ok_root_3_4_6_b9_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6880)
            · exact ok_root_3_4_6_b9_b22
            · exact ok_root_3_4_6_b9_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6916)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6914)
            · exact ok_root_3_4_6_b9_b24
            · exact ok_root_3_4_6_b9_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6915)
            · exact ok_root_3_4_6_b9_b26
            · exact ok_root_3_4_6_b9_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6938)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6917)
            · exact ok_root_3_4_6_b9_b28
            · exact ok_root_3_4_6_b9_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6939)
            · exact ok_root_3_4_6_b9_b30
            · exact ok_root_3_4_6_b9_b31

private theorem ok_root_3_4_6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.l T4_4.r T5_6.l suffix6940 = some suffix6940 := by decide +kernel

private theorem ok_root_3_4_6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.l T4_4.r T5_6.r suffix6940 = some suffix6949 := by decide +kernel

private theorem ok_root_3_4_6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.r T4_4.l T5_6.l suffix6949 = some suffix6952 := by decide +kernel

private theorem ok_root_3_4_6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.r T4_4.l T5_6.r suffix6952 = some suffix7190 := by decide +kernel

private theorem ok_root_3_4_6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.l T2_4.r T3_3.r T4_4.r T5_6.l suffix7190 = some suffix7191 := by decide +kernel

private theorem ok_root_3_4_6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.l T2_4.r T3_3.r T4_4.r T5_6.r suffix7191 = some suffix7230 := by decide +kernel

private theorem ok_root_3_4_6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.l T4_4.l T5_6.l suffix7230 = some suffix7233 := by decide +kernel

private theorem ok_root_3_4_6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.l T4_4.l T5_6.r suffix7233 = some suffix7316 := by decide +kernel

private theorem ok_root_3_4_6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.l T4_4.r T5_6.l suffix7316 = some suffix7316 := by decide +kernel

private theorem ok_root_3_4_6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.l T4_4.r T5_6.r suffix7316 = some suffix7317 := by decide +kernel

private theorem ok_root_3_4_6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.r T4_4.l T5_6.l suffix7317 = some suffix7317 := by decide +kernel

private theorem ok_root_3_4_6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.r T4_4.l T5_6.r suffix7317 = some suffix7324 := by decide +kernel

private theorem ok_root_3_4_6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.l T3_3.r T4_4.r T5_6.l suffix7324 = some suffix7324 := by decide +kernel

private theorem ok_root_3_4_6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.l T3_3.r T4_4.r T5_6.r suffix7324 = some suffix7328 := by decide +kernel

private theorem ok_root_3_4_6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.l T4_4.l T5_6.l suffix7328 = some suffix7330 := by decide +kernel

private theorem ok_root_3_4_6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.l T4_4.l T5_6.r suffix7330 = some suffix7469 := by decide +kernel

private theorem ok_root_3_4_6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_6.l suffix7469 = some suffix7469 := by decide +kernel

private theorem ok_root_3_4_6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_6.r suffix7469 = some suffix7472 := by decide +kernel

private theorem ok_root_3_4_6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_6.l suffix7472 = some suffix7473 := by decide +kernel

private theorem ok_root_3_4_6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_6.r suffix7473 = some suffix7580 := by decide +kernel

private theorem ok_root_3_4_6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.l.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_6.l suffix7580 = some suffix7580 := by decide +kernel

private theorem ok_root_3_4_6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_6.r.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_6.r suffix7580 = some suffix7587 := by decide +kernel

private theorem ok_root_3_4_6 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_6.v) T1_7 T2_4 T3_3 T4_4 T5_6 suffix5457 = some suffix7587 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_3 T4_4 T5_6 suffix5458 = some suffix7587
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7230)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6602)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6306)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6288)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix5471)
            · exact ok_root_3_4_6_b0
            · exact ok_root_3_4_6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6289)
            · exact ok_root_3_4_6_b2
            · exact ok_root_3_4_6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6559)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6311)
            · exact ok_root_3_4_6_b4
            · exact ok_root_3_4_6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6560)
            · exact ok_root_3_4_6_b6
            · exact ok_root_3_4_6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6949)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6607)
            · exact ok_root_3_4_6_b8
            · exact ok_root_3_4_6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6940)
            · exact ok_root_3_4_6_b10
            · exact ok_root_3_4_6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7190)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix6952)
            · exact ok_root_3_4_6_b12
            · exact ok_root_3_4_6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7191)
            · exact ok_root_3_4_6_b14
            · exact ok_root_3_4_6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7328)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7316)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7233)
            · exact ok_root_3_4_6_b16
            · exact ok_root_3_4_6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7316)
            · exact ok_root_3_4_6_b18
            · exact ok_root_3_4_6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7317)
            · exact ok_root_3_4_6_b20
            · exact ok_root_3_4_6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7324)
            · exact ok_root_3_4_6_b22
            · exact ok_root_3_4_6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7472)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7330)
            · exact ok_root_3_4_6_b24
            · exact ok_root_3_4_6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7469)
            · exact ok_root_3_4_6_b26
            · exact ok_root_3_4_6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7473)
            · exact ok_root_3_4_6_b28
            · exact ok_root_3_4_6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7580)
            · exact ok_root_3_4_6_b30
            · exact ok_root_3_4_6_b31

private theorem ok_root_3_4_7_b0_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.l suffix7589 = some suffix7622 := by decide +kernel

private theorem ok_root_3_4_7_b0_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.r suffix7622 = some suffix7655 := by decide +kernel

private theorem ok_root_3_4_7_b0_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.l suffix7655 = some suffix7688 := by decide +kernel

private theorem ok_root_3_4_7_b0_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.r suffix7688 = some suffix7721 := by decide +kernel

private theorem ok_root_3_4_7_b0_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.l suffix7721 = some suffix7754 := by decide +kernel

private theorem ok_root_3_4_7_b0_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.r suffix7754 = some suffix7787 := by decide +kernel

private theorem ok_root_3_4_7_b0_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.l suffix7787 = some suffix7820 := by decide +kernel

private theorem ok_root_3_4_7_b0_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.r suffix7820 = some suffix7853 := by decide +kernel

private theorem ok_root_3_4_7_b0_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.l suffix7853 = some suffix7886 := by decide +kernel

private theorem ok_root_3_4_7_b0_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.r suffix7886 = some suffix7919 := by decide +kernel

private theorem ok_root_3_4_7_b0_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.l suffix7919 = some suffix7952 := by decide +kernel

private theorem ok_root_3_4_7_b0_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.r suffix7952 = some suffix7985 := by decide +kernel

private theorem ok_root_3_4_7_b0_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.l suffix7985 = some suffix8018 := by decide +kernel

private theorem ok_root_3_4_7_b0_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.r suffix8018 = some suffix8051 := by decide +kernel

private theorem ok_root_3_4_7_b0_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.l suffix8051 = some suffix8084 := by decide +kernel

private theorem ok_root_3_4_7_b0_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.r suffix8084 = some suffix8117 := by decide +kernel

private theorem ok_root_3_4_7_b0_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.l suffix8117 = some suffix8150 := by decide +kernel

private theorem ok_root_3_4_7_b0_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.l T5_7.l.r suffix8150 = some suffix8151 := by decide +kernel

private theorem ok_root_3_4_7_b0_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.l suffix8151 = some suffix8184 := by decide +kernel

private theorem ok_root_3_4_7_b0_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.l.r T5_7.l.r suffix8184 = some suffix8185 := by decide +kernel

private theorem ok_root_3_4_7_b0_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.l suffix8185 = some suffix8218 := by decide +kernel

private theorem ok_root_3_4_7_b0_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.l T5_7.l.r suffix8218 = some suffix8219 := by decide +kernel

private theorem ok_root_3_4_7_b0_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.l suffix8219 = some suffix8252 := by decide +kernel

private theorem ok_root_3_4_7_b0_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.l.r T5_7.l.r suffix8252 = some suffix8285 := by decide +kernel

private theorem ok_root_3_4_7_b0_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.l suffix8285 = some suffix8318 := by decide +kernel

private theorem ok_root_3_4_7_b0_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.l T5_7.l.r suffix8318 = some suffix8319 := by decide +kernel

private theorem ok_root_3_4_7_b0_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.l suffix8319 = some suffix8352 := by decide +kernel

private theorem ok_root_3_4_7_b0_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.l.r T5_7.l.r suffix8352 = some suffix8353 := by decide +kernel

private theorem ok_root_3_4_7_b0_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.l suffix8353 = some suffix8386 := by decide +kernel

private theorem ok_root_3_4_7_b0_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.l T5_7.l.r suffix8386 = some suffix8419 := by decide +kernel

private theorem ok_root_3_4_7_b0_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.l suffix8419 = some suffix8452 := by decide +kernel

private theorem ok_root_3_4_7_b0_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.l.r T5_7.l.r suffix8452 = some suffix8485 := by decide +kernel

private theorem ok_root_3_4_7_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.l T4_4.l T5_7.l suffix7588 = some suffix8485 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.l T4_4.l T5_7.l suffix7589 = some suffix8485
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8117)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7853)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7721)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7655)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7622)
            · exact ok_root_3_4_7_b0_b0
            · exact ok_root_3_4_7_b0_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7688)
            · exact ok_root_3_4_7_b0_b2
            · exact ok_root_3_4_7_b0_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7787)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7754)
            · exact ok_root_3_4_7_b0_b4
            · exact ok_root_3_4_7_b0_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7820)
            · exact ok_root_3_4_7_b0_b6
            · exact ok_root_3_4_7_b0_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7985)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7919)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7886)
            · exact ok_root_3_4_7_b0_b8
            · exact ok_root_3_4_7_b0_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix7952)
            · exact ok_root_3_4_7_b0_b10
            · exact ok_root_3_4_7_b0_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8051)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8018)
            · exact ok_root_3_4_7_b0_b12
            · exact ok_root_3_4_7_b0_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8084)
            · exact ok_root_3_4_7_b0_b14
            · exact ok_root_3_4_7_b0_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8285)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8185)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8151)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8150)
            · exact ok_root_3_4_7_b0_b16
            · exact ok_root_3_4_7_b0_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8184)
            · exact ok_root_3_4_7_b0_b18
            · exact ok_root_3_4_7_b0_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8219)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8218)
            · exact ok_root_3_4_7_b0_b20
            · exact ok_root_3_4_7_b0_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8252)
            · exact ok_root_3_4_7_b0_b22
            · exact ok_root_3_4_7_b0_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8353)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8319)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8318)
            · exact ok_root_3_4_7_b0_b24
            · exact ok_root_3_4_7_b0_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8352)
            · exact ok_root_3_4_7_b0_b26
            · exact ok_root_3_4_7_b0_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8419)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8386)
            · exact ok_root_3_4_7_b0_b28
            · exact ok_root_3_4_7_b0_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8452)
            · exact ok_root_3_4_7_b0_b30
            · exact ok_root_3_4_7_b0_b31

private theorem ok_root_3_4_7_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.l T4_4.l T5_7.r suffix8485 = some suffix8511 := by decide +kernel

private theorem ok_root_3_4_7_b2_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.l suffix8512 = some suffix8545 := by decide +kernel

private theorem ok_root_3_4_7_b2_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.r suffix8545 = some suffix8578 := by decide +kernel

private theorem ok_root_3_4_7_b2_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.l suffix8578 = some suffix8579 := by decide +kernel

private theorem ok_root_3_4_7_b2_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.r suffix8579 = some suffix8580 := by decide +kernel

private theorem ok_root_3_4_7_b2_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.l suffix8580 = some suffix8613 := by decide +kernel

private theorem ok_root_3_4_7_b2_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.r suffix8613 = some suffix8646 := by decide +kernel

private theorem ok_root_3_4_7_b2_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.l suffix8646 = some suffix8647 := by decide +kernel

private theorem ok_root_3_4_7_b2_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.r suffix8647 = some suffix8648 := by decide +kernel

private theorem ok_root_3_4_7_b2_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.l suffix8648 = some suffix8649 := by decide +kernel

private theorem ok_root_3_4_7_b2_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.r suffix8649 = some suffix8679 := by decide +kernel

private theorem ok_root_3_4_7_b2_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.l suffix8679 = some suffix8680 := by decide +kernel

private theorem ok_root_3_4_7_b2_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.r suffix8680 = some suffix8681 := by decide +kernel

private theorem ok_root_3_4_7_b2_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.l suffix8681 = some suffix8714 := by decide +kernel

private theorem ok_root_3_4_7_b2_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.r suffix8714 = some suffix8747 := by decide +kernel

private theorem ok_root_3_4_7_b2_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.l suffix8747 = some suffix8748 := by decide +kernel

private theorem ok_root_3_4_7_b2_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.r suffix8748 = some suffix8749 := by decide +kernel

private theorem ok_root_3_4_7_b2_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.l suffix8749 = some suffix8750 := by decide +kernel

private theorem ok_root_3_4_7_b2_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.r.l T5_7.l.r suffix8750 = some suffix8751 := by decide +kernel

private theorem ok_root_3_4_7_b2_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.l suffix8751 = some suffix8752 := by decide +kernel

private theorem ok_root_3_4_7_b2_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.l T4_4.r.r T5_7.l.r suffix8752 = some suffix8753 := by decide +kernel

private theorem ok_root_3_4_7_b2_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.l suffix8753 = some suffix8784 := by decide +kernel

private theorem ok_root_3_4_7_b2_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.r.l T5_7.l.r suffix8784 = some suffix8816 := by decide +kernel

private theorem ok_root_3_4_7_b2_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.l suffix8816 = some suffix8817 := by decide +kernel

private theorem ok_root_3_4_7_b2_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.l.r T4_4.r.r T5_7.l.r suffix8817 = some suffix8818 := by decide +kernel

private theorem ok_root_3_4_7_b2_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.l suffix8818 = some suffix8819 := by decide +kernel

private theorem ok_root_3_4_7_b2_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.r.l T5_7.l.r suffix8819 = some suffix8820 := by decide +kernel

private theorem ok_root_3_4_7_b2_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.l suffix8820 = some suffix8821 := by decide +kernel

private theorem ok_root_3_4_7_b2_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.l T4_4.r.r T5_7.l.r suffix8821 = some suffix8822 := by decide +kernel

private theorem ok_root_3_4_7_b2_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.l suffix8822 = some suffix8855 := by decide +kernel

private theorem ok_root_3_4_7_b2_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.r.l T5_7.l.r suffix8855 = some suffix8888 := by decide +kernel

private theorem ok_root_3_4_7_b2_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.l suffix8888 = some suffix8889 := by decide +kernel

private theorem ok_root_3_4_7_b2_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.l.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.l.r T4_4.r.r T5_7.l.r suffix8889 = some suffix8890 := by decide +kernel

private theorem ok_root_3_4_7_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.l T4_4.r T5_7.l suffix8511 = some suffix8890 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.l T4_4.r T5_7.l suffix8512 = some suffix8890
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8749)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8648)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8580)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8578)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8545)
            · exact ok_root_3_4_7_b2_b0
            · exact ok_root_3_4_7_b2_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8579)
            · exact ok_root_3_4_7_b2_b2
            · exact ok_root_3_4_7_b2_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8646)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8613)
            · exact ok_root_3_4_7_b2_b4
            · exact ok_root_3_4_7_b2_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8647)
            · exact ok_root_3_4_7_b2_b6
            · exact ok_root_3_4_7_b2_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8681)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8649)
            · exact ok_root_3_4_7_b2_b8
            · exact ok_root_3_4_7_b2_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8680)
            · exact ok_root_3_4_7_b2_b10
            · exact ok_root_3_4_7_b2_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8747)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8714)
            · exact ok_root_3_4_7_b2_b12
            · exact ok_root_3_4_7_b2_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8748)
            · exact ok_root_3_4_7_b2_b14
            · exact ok_root_3_4_7_b2_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8818)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8753)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8750)
            · exact ok_root_3_4_7_b2_b16
            · exact ok_root_3_4_7_b2_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8752)
            · exact ok_root_3_4_7_b2_b18
            · exact ok_root_3_4_7_b2_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8816)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8784)
            · exact ok_root_3_4_7_b2_b20
            · exact ok_root_3_4_7_b2_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8817)
            · exact ok_root_3_4_7_b2_b22
            · exact ok_root_3_4_7_b2_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8822)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8820)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8819)
            · exact ok_root_3_4_7_b2_b24
            · exact ok_root_3_4_7_b2_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8821)
            · exact ok_root_3_4_7_b2_b26
            · exact ok_root_3_4_7_b2_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8888)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8855)
            · exact ok_root_3_4_7_b2_b28
            · exact ok_root_3_4_7_b2_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8889)
            · exact ok_root_3_4_7_b2_b30
            · exact ok_root_3_4_7_b2_b31

private theorem ok_root_3_4_7_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.l T4_4.r T5_7.r suffix8890 = some suffix8987 := by decide +kernel

private theorem ok_root_3_4_7_b4_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.l.l T5_7.l.l suffix8988 = some suffix9020 := by decide +kernel

private theorem ok_root_3_4_7_b4_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.l.l T5_7.l.r suffix9020 = some suffix9021 := by decide +kernel

private theorem ok_root_3_4_7_b4_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.l.r T5_7.l.l suffix9021 = some suffix9054 := by decide +kernel

private theorem ok_root_3_4_7_b4_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.l.r T5_7.l.r suffix9054 = some suffix9087 := by decide +kernel

private theorem ok_root_3_4_7_b4_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.l.l T5_7.l.l suffix9087 = some suffix9088 := by decide +kernel

private theorem ok_root_3_4_7_b4_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.l.l T5_7.l.r suffix9088 = some suffix9089 := by decide +kernel

private theorem ok_root_3_4_7_b4_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.l.r T5_7.l.l suffix9089 = some suffix9090 := by decide +kernel

private theorem ok_root_3_4_7_b4_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.l.r T5_7.l.r suffix9090 = some suffix9091 := by decide +kernel

private theorem ok_root_3_4_7_b4_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.l.l T5_7.l.l suffix9091 = some suffix9124 := by decide +kernel

private theorem ok_root_3_4_7_b4_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.l.l T5_7.l.r suffix9124 = some suffix9154 := by decide +kernel

private theorem ok_root_3_4_7_b4_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.l.r T5_7.l.l suffix9154 = some suffix9187 := by decide +kernel

private theorem ok_root_3_4_7_b4_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.l.r T5_7.l.r suffix9187 = some suffix9220 := by decide +kernel

private theorem ok_root_3_4_7_b4_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.l.l T5_7.l.l suffix9220 = some suffix9221 := by decide +kernel

private theorem ok_root_3_4_7_b4_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.l.l T5_7.l.r suffix9221 = some suffix9222 := by decide +kernel

private theorem ok_root_3_4_7_b4_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.l.r T5_7.l.l suffix9222 = some suffix9223 := by decide +kernel

private theorem ok_root_3_4_7_b4_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.l.r T5_7.l.r suffix9223 = some suffix9224 := by decide +kernel

private theorem ok_root_3_4_7_b4_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.l.l T5_7.l.l suffix9224 = some suffix9225 := by decide +kernel

private theorem ok_root_3_4_7_b4_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.l.l T5_7.l.r suffix9225 = some suffix9226 := by decide +kernel

private theorem ok_root_3_4_7_b4_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.l.r T5_7.l.l suffix9226 = some suffix9256 := by decide +kernel

private theorem ok_root_3_4_7_b4_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.l.r T5_7.l.r suffix9256 = some suffix9257 := by decide +kernel

private theorem ok_root_3_4_7_b4_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.l.l T5_7.l.l suffix9257 = some suffix9258 := by decide +kernel

private theorem ok_root_3_4_7_b4_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.l.l T5_7.l.r suffix9258 = some suffix9258 := by decide +kernel

private theorem ok_root_3_4_7_b4_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.l.r T5_7.l.l suffix9258 = some suffix9259 := by decide +kernel

private theorem ok_root_3_4_7_b4_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.l.r T5_7.l.r suffix9259 = some suffix9260 := by decide +kernel

private theorem ok_root_3_4_7_b4_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.l.l T5_7.l.l suffix9260 = some suffix9293 := by decide +kernel

private theorem ok_root_3_4_7_b4_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.l.l T5_7.l.r suffix9293 = some suffix9294 := by decide +kernel

private theorem ok_root_3_4_7_b4_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.l.r T5_7.l.l suffix9294 = some suffix9327 := by decide +kernel

private theorem ok_root_3_4_7_b4_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.l.r T5_7.l.r suffix9327 = some suffix9360 := by decide +kernel

private theorem ok_root_3_4_7_b4_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.l.l T5_7.l.l suffix9360 = some suffix9361 := by decide +kernel

private theorem ok_root_3_4_7_b4_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.l.l T5_7.l.r suffix9361 = some suffix9362 := by decide +kernel

private theorem ok_root_3_4_7_b4_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.l.r T5_7.l.l suffix9362 = some suffix9363 := by decide +kernel

private theorem ok_root_3_4_7_b4_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.l.r T5_7.l.r suffix9363 = some suffix9364 := by decide +kernel

private theorem ok_root_3_4_7_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.r T4_4.l T5_7.l suffix8987 = some suffix9364 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.r T4_4.l T5_7.l suffix8988 = some suffix9364
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9224)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9091)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9087)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9021)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9020)
            · exact ok_root_3_4_7_b4_b0
            · exact ok_root_3_4_7_b4_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9054)
            · exact ok_root_3_4_7_b4_b2
            · exact ok_root_3_4_7_b4_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9089)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9088)
            · exact ok_root_3_4_7_b4_b4
            · exact ok_root_3_4_7_b4_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9090)
            · exact ok_root_3_4_7_b4_b6
            · exact ok_root_3_4_7_b4_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9220)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9154)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9124)
            · exact ok_root_3_4_7_b4_b8
            · exact ok_root_3_4_7_b4_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9187)
            · exact ok_root_3_4_7_b4_b10
            · exact ok_root_3_4_7_b4_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9222)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9221)
            · exact ok_root_3_4_7_b4_b12
            · exact ok_root_3_4_7_b4_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9223)
            · exact ok_root_3_4_7_b4_b14
            · exact ok_root_3_4_7_b4_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9260)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9257)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9226)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9225)
            · exact ok_root_3_4_7_b4_b16
            · exact ok_root_3_4_7_b4_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9256)
            · exact ok_root_3_4_7_b4_b18
            · exact ok_root_3_4_7_b4_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9258)
            · exact ok_root_3_4_7_b4_b20
            · exact ok_root_3_4_7_b4_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9259)
            · exact ok_root_3_4_7_b4_b22
            · exact ok_root_3_4_7_b4_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9360)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9294)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9293)
            · exact ok_root_3_4_7_b4_b24
            · exact ok_root_3_4_7_b4_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9327)
            · exact ok_root_3_4_7_b4_b26
            · exact ok_root_3_4_7_b4_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9362)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9361)
            · exact ok_root_3_4_7_b4_b28
            · exact ok_root_3_4_7_b4_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9363)
            · exact ok_root_3_4_7_b4_b30
            · exact ok_root_3_4_7_b4_b31

private theorem ok_root_3_4_7_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.r T4_4.l T5_7.r suffix9364 = some suffix9380 := by decide +kernel

private theorem ok_root_3_4_7_b6_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.r.l T5_7.l.l suffix9381 = some suffix9414 := by decide +kernel

private theorem ok_root_3_4_7_b6_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.r.l T5_7.l.r suffix9414 = some suffix9447 := by decide +kernel

private theorem ok_root_3_4_7_b6_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.r.r T5_7.l.l suffix9447 = some suffix9448 := by decide +kernel

private theorem ok_root_3_4_7_b6_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.l T4_4.r.r T5_7.l.r suffix9448 = some suffix9475 := by decide +kernel

private theorem ok_root_3_4_7_b6_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.r.l T5_7.l.l suffix9475 = some suffix9476 := by decide +kernel

private theorem ok_root_3_4_7_b6_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.r.l T5_7.l.r suffix9476 = some suffix9477 := by decide +kernel

private theorem ok_root_3_4_7_b6_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.r.r T5_7.l.l suffix9477 = some suffix9478 := by decide +kernel

private theorem ok_root_3_4_7_b6_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.l T3_3.r.r T4_4.r.r T5_7.l.r suffix9478 = some suffix9479 := by decide +kernel

private theorem ok_root_3_4_7_b6_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.r.l T5_7.l.l suffix9479 = some suffix9512 := by decide +kernel

private theorem ok_root_3_4_7_b6_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.r.l T5_7.l.r suffix9512 = some suffix9545 := by decide +kernel

private theorem ok_root_3_4_7_b6_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.r.r T5_7.l.l suffix9545 = some suffix9546 := by decide +kernel

private theorem ok_root_3_4_7_b6_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.l T4_4.r.r T5_7.l.r suffix9546 = some suffix9579 := by decide +kernel

private theorem ok_root_3_4_7_b6_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.r.l T5_7.l.l suffix9579 = some suffix9612 := by decide +kernel

private theorem ok_root_3_4_7_b6_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.r.l T5_7.l.r suffix9612 = some suffix9645 := by decide +kernel

private theorem ok_root_3_4_7_b6_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.r.r T5_7.l.l suffix9645 = some suffix9646 := by decide +kernel

private theorem ok_root_3_4_7_b6_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.l.r T3_3.r.r T4_4.r.r T5_7.l.r suffix9646 = some suffix9677 := by decide +kernel

private theorem ok_root_3_4_7_b6_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.r.l T5_7.l.l suffix9677 = some suffix9678 := by decide +kernel

private theorem ok_root_3_4_7_b6_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.r.l T5_7.l.r suffix9678 = some suffix9679 := by decide +kernel

private theorem ok_root_3_4_7_b6_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.r.r T5_7.l.l suffix9679 = some suffix9680 := by decide +kernel

private theorem ok_root_3_4_7_b6_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.l T4_4.r.r T5_7.l.r suffix9680 = some suffix9681 := by decide +kernel

private theorem ok_root_3_4_7_b6_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.r.l T5_7.l.l suffix9681 = some suffix9682 := by decide +kernel

private theorem ok_root_3_4_7_b6_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.r.l T5_7.l.r suffix9682 = some suffix9683 := by decide +kernel

private theorem ok_root_3_4_7_b6_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.r.r T5_7.l.l suffix9683 = some suffix9684 := by decide +kernel

private theorem ok_root_3_4_7_b6_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.l T3_3.r.r T4_4.r.r T5_7.l.r suffix9684 = some suffix9685 := by decide +kernel

private theorem ok_root_3_4_7_b6_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.r.l T5_7.l.l suffix9685 = some suffix9718 := by decide +kernel

private theorem ok_root_3_4_7_b6_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.r.l T5_7.l.r suffix9718 = some suffix9751 := by decide +kernel

private theorem ok_root_3_4_7_b6_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.r.r T5_7.l.l suffix9751 = some suffix9752 := by decide +kernel

private theorem ok_root_3_4_7_b6_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.l T4_4.r.r T5_7.l.r suffix9752 = some suffix9783 := by decide +kernel

private theorem ok_root_3_4_7_b6_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.r.l T5_7.l.l suffix9783 = some suffix9810 := by decide +kernel

private theorem ok_root_3_4_7_b6_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.r.l T5_7.l.r suffix9810 = some suffix9842 := by decide +kernel

private theorem ok_root_3_4_7_b6_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.r.r T5_7.l.l suffix9842 = some suffix9843 := by decide +kernel

private theorem ok_root_3_4_7_b6_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.l.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.l.r T3_3.r.r T4_4.r.r T5_7.l.r suffix9843 = some suffix9844 := by decide +kernel

private theorem ok_root_3_4_7_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.l T3_3.r T4_4.r T5_7.l suffix9380 = some suffix9844 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.l T3_3.r T4_4.r T5_7.l suffix9381 = some suffix9844
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9677)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9479)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9475)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9447)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9414)
            · exact ok_root_3_4_7_b6_b0
            · exact ok_root_3_4_7_b6_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9448)
            · exact ok_root_3_4_7_b6_b2
            · exact ok_root_3_4_7_b6_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9477)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9476)
            · exact ok_root_3_4_7_b6_b4
            · exact ok_root_3_4_7_b6_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9478)
            · exact ok_root_3_4_7_b6_b6
            · exact ok_root_3_4_7_b6_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9579)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9545)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9512)
            · exact ok_root_3_4_7_b6_b8
            · exact ok_root_3_4_7_b6_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9546)
            · exact ok_root_3_4_7_b6_b10
            · exact ok_root_3_4_7_b6_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9645)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9612)
            · exact ok_root_3_4_7_b6_b12
            · exact ok_root_3_4_7_b6_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9646)
            · exact ok_root_3_4_7_b6_b14
            · exact ok_root_3_4_7_b6_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9685)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9681)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9679)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9678)
            · exact ok_root_3_4_7_b6_b16
            · exact ok_root_3_4_7_b6_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9680)
            · exact ok_root_3_4_7_b6_b18
            · exact ok_root_3_4_7_b6_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9683)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9682)
            · exact ok_root_3_4_7_b6_b20
            · exact ok_root_3_4_7_b6_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9684)
            · exact ok_root_3_4_7_b6_b22
            · exact ok_root_3_4_7_b6_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9783)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9751)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9718)
            · exact ok_root_3_4_7_b6_b24
            · exact ok_root_3_4_7_b6_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9752)
            · exact ok_root_3_4_7_b6_b26
            · exact ok_root_3_4_7_b6_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9842)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9810)
            · exact ok_root_3_4_7_b6_b28
            · exact ok_root_3_4_7_b6_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9843)
            · exact ok_root_3_4_7_b6_b30
            · exact ok_root_3_4_7_b6_b31

private theorem ok_root_3_4_7_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.l T3_3.r T4_4.r T5_7.r suffix9844 = some suffix10012 := by decide +kernel

private theorem ok_root_3_4_7_b8_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix10013 = some suffix10046 := by decide +kernel

private theorem ok_root_3_4_7_b8_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix10046 = some suffix10047 := by decide +kernel

private theorem ok_root_3_4_7_b8_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix10047 = some suffix10048 := by decide +kernel

private theorem ok_root_3_4_7_b8_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix10048 = some suffix10049 := by decide +kernel

private theorem ok_root_3_4_7_b8_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix10049 = some suffix10082 := by decide +kernel

private theorem ok_root_3_4_7_b8_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix10082 = some suffix10113 := by decide +kernel

private theorem ok_root_3_4_7_b8_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix10113 = some suffix10146 := by decide +kernel

private theorem ok_root_3_4_7_b8_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix10146 = some suffix10179 := by decide +kernel

private theorem ok_root_3_4_7_b8_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix10179 = some suffix10180 := by decide +kernel

private theorem ok_root_3_4_7_b8_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix10180 = some suffix10181 := by decide +kernel

private theorem ok_root_3_4_7_b8_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix10181 = some suffix10182 := by decide +kernel

private theorem ok_root_3_4_7_b8_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix10182 = some suffix10183 := by decide +kernel

private theorem ok_root_3_4_7_b8_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix10183 = some suffix10184 := by decide +kernel

private theorem ok_root_3_4_7_b8_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix10184 = some suffix10185 := by decide +kernel

private theorem ok_root_3_4_7_b8_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix10185 = some suffix10186 := by decide +kernel

private theorem ok_root_3_4_7_b8_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix10186 = some suffix10187 := by decide +kernel

private theorem ok_root_3_4_7_b8_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.l T5_7.l.l suffix10187 = some suffix10220 := by decide +kernel

private theorem ok_root_3_4_7_b8_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.l T5_7.l.r suffix10220 = some suffix10221 := by decide +kernel

private theorem ok_root_3_4_7_b8_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.r T5_7.l.l suffix10221 = some suffix10251 := by decide +kernel

private theorem ok_root_3_4_7_b8_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.l.l T4_4.l.r T5_7.l.r suffix10251 = some suffix10252 := by decide +kernel

private theorem ok_root_3_4_7_b8_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.l T5_7.l.l suffix10252 = some suffix10285 := by decide +kernel

private theorem ok_root_3_4_7_b8_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.l T5_7.l.r suffix10285 = some suffix10317 := by decide +kernel

private theorem ok_root_3_4_7_b8_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.r T5_7.l.l suffix10317 = some suffix10350 := by decide +kernel

private theorem ok_root_3_4_7_b8_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.l.r T4_4.l.r T5_7.l.r suffix10350 = some suffix10383 := by decide +kernel

private theorem ok_root_3_4_7_b8_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.l T5_7.l.l suffix10383 = some suffix10384 := by decide +kernel

private theorem ok_root_3_4_7_b8_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.l T5_7.l.r suffix10384 = some suffix10385 := by decide +kernel

private theorem ok_root_3_4_7_b8_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.r T5_7.l.l suffix10385 = some suffix10386 := by decide +kernel

private theorem ok_root_3_4_7_b8_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.l.l T4_4.l.r T5_7.l.r suffix10386 = some suffix10387 := by decide +kernel

private theorem ok_root_3_4_7_b8_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.l T5_7.l.l suffix10387 = some suffix10388 := by decide +kernel

private theorem ok_root_3_4_7_b8_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.l T5_7.l.r suffix10388 = some suffix10389 := by decide +kernel

private theorem ok_root_3_4_7_b8_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.r T5_7.l.l suffix10389 = some suffix10390 := by decide +kernel

private theorem ok_root_3_4_7_b8_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.l.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.l.r T4_4.l.r T5_7.l.r suffix10390 = some suffix10391 := by decide +kernel

private theorem ok_root_3_4_7_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.l T4_4.l T5_7.l suffix10012 = some suffix10391 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.r T3_3.l T4_4.l T5_7.l suffix10013 = some suffix10391
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10187)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10179)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10049)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10047)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10046)
            · exact ok_root_3_4_7_b8_b0
            · exact ok_root_3_4_7_b8_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10048)
            · exact ok_root_3_4_7_b8_b2
            · exact ok_root_3_4_7_b8_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10113)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10082)
            · exact ok_root_3_4_7_b8_b4
            · exact ok_root_3_4_7_b8_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10146)
            · exact ok_root_3_4_7_b8_b6
            · exact ok_root_3_4_7_b8_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10183)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10181)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10180)
            · exact ok_root_3_4_7_b8_b8
            · exact ok_root_3_4_7_b8_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10182)
            · exact ok_root_3_4_7_b8_b10
            · exact ok_root_3_4_7_b8_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10185)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10184)
            · exact ok_root_3_4_7_b8_b12
            · exact ok_root_3_4_7_b8_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10186)
            · exact ok_root_3_4_7_b8_b14
            · exact ok_root_3_4_7_b8_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10383)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10252)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10221)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10220)
            · exact ok_root_3_4_7_b8_b16
            · exact ok_root_3_4_7_b8_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10251)
            · exact ok_root_3_4_7_b8_b18
            · exact ok_root_3_4_7_b8_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10317)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10285)
            · exact ok_root_3_4_7_b8_b20
            · exact ok_root_3_4_7_b8_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10350)
            · exact ok_root_3_4_7_b8_b22
            · exact ok_root_3_4_7_b8_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10387)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10385)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10384)
            · exact ok_root_3_4_7_b8_b24
            · exact ok_root_3_4_7_b8_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10386)
            · exact ok_root_3_4_7_b8_b26
            · exact ok_root_3_4_7_b8_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10389)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10388)
            · exact ok_root_3_4_7_b8_b28
            · exact ok_root_3_4_7_b8_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10390)
            · exact ok_root_3_4_7_b8_b30
            · exact ok_root_3_4_7_b8_b31

private theorem ok_root_3_4_7_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.l T4_4.l T5_7.r suffix10391 = some suffix10406 := by decide +kernel

private theorem ok_root_3_4_7_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.l T4_4.r T5_7.l suffix10406 = some suffix10515 := by decide +kernel

private theorem ok_root_3_4_7_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.l T4_4.r T5_7.r suffix10515 = some suffix10530 := by decide +kernel

private theorem ok_root_3_4_7_b12_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.l.l T5_7.l.l suffix10531 = some suffix10564 := by decide +kernel

private theorem ok_root_3_4_7_b12_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.l.l T5_7.l.r suffix10564 = some suffix10565 := by decide +kernel

private theorem ok_root_3_4_7_b12_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.l.r T5_7.l.l suffix10565 = some suffix10598 := by decide +kernel

private theorem ok_root_3_4_7_b12_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.l.r T5_7.l.r suffix10598 = some suffix10631 := by decide +kernel

private theorem ok_root_3_4_7_b12_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.l.l T5_7.l.l suffix10631 = some suffix10632 := by decide +kernel

private theorem ok_root_3_4_7_b12_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.l.l T5_7.l.r suffix10632 = some suffix10633 := by decide +kernel

private theorem ok_root_3_4_7_b12_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.l.r T5_7.l.l suffix10633 = some suffix10666 := by decide +kernel

private theorem ok_root_3_4_7_b12_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.l.r T5_7.l.r suffix10666 = some suffix10693 := by decide +kernel

private theorem ok_root_3_4_7_b12_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.l.l T5_7.l.l suffix10693 = some suffix10694 := by decide +kernel

private theorem ok_root_3_4_7_b12_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.l.l T5_7.l.r suffix10694 = some suffix10695 := by decide +kernel

private theorem ok_root_3_4_7_b12_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.l.r T5_7.l.l suffix10695 = some suffix10696 := by decide +kernel

private theorem ok_root_3_4_7_b12_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.l.r T5_7.l.r suffix10696 = some suffix10697 := by decide +kernel

private theorem ok_root_3_4_7_b12_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.l.l T5_7.l.l suffix10697 = some suffix10698 := by decide +kernel

private theorem ok_root_3_4_7_b12_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.l.l T5_7.l.r suffix10698 = some suffix10699 := by decide +kernel

private theorem ok_root_3_4_7_b12_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.l.r T5_7.l.l suffix10699 = some suffix10700 := by decide +kernel

private theorem ok_root_3_4_7_b12_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.l.r T5_7.l.r suffix10700 = some suffix10701 := by decide +kernel

private theorem ok_root_3_4_7_b12_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.l.l T5_7.l.l suffix10701 = some suffix10734 := by decide +kernel

private theorem ok_root_3_4_7_b12_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.l.l T5_7.l.r suffix10734 = some suffix10735 := by decide +kernel

private theorem ok_root_3_4_7_b12_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.l.r T5_7.l.l suffix10735 = some suffix10768 := by decide +kernel

private theorem ok_root_3_4_7_b12_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.l.r T5_7.l.r suffix10768 = some suffix10801 := by decide +kernel

private theorem ok_root_3_4_7_b12_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.l.l T5_7.l.l suffix10801 = some suffix10802 := by decide +kernel

private theorem ok_root_3_4_7_b12_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.l.l T5_7.l.r suffix10802 = some suffix10803 := by decide +kernel

private theorem ok_root_3_4_7_b12_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.l.r T5_7.l.l suffix10803 = some suffix10836 := by decide +kernel

private theorem ok_root_3_4_7_b12_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.l.r T5_7.l.r suffix10836 = some suffix10868 := by decide +kernel

private theorem ok_root_3_4_7_b12_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.l.l T5_7.l.l suffix10868 = some suffix10895 := by decide +kernel

private theorem ok_root_3_4_7_b12_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.l.l T5_7.l.r suffix10895 = some suffix10896 := by decide +kernel

private theorem ok_root_3_4_7_b12_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.l.r T5_7.l.l suffix10896 = some suffix10929 := by decide +kernel

private theorem ok_root_3_4_7_b12_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.l.r T5_7.l.r suffix10929 = some suffix10960 := by decide +kernel

private theorem ok_root_3_4_7_b12_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.l.l T5_7.l.l suffix10960 = some suffix10961 := by decide +kernel

private theorem ok_root_3_4_7_b12_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.l.l T5_7.l.r suffix10961 = some suffix10962 := by decide +kernel

private theorem ok_root_3_4_7_b12_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.l.r T5_7.l.l suffix10962 = some suffix10993 := by decide +kernel

private theorem ok_root_3_4_7_b12_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.l.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.l.r T5_7.l.r suffix10993 = some suffix10994 := by decide +kernel

private theorem ok_root_3_4_7_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.r T4_4.l T5_7.l suffix10530 = some suffix10994 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.r T3_3.r T4_4.l T5_7.l suffix10531 = some suffix10994
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10701)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10693)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10631)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10565)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10564)
            · exact ok_root_3_4_7_b12_b0
            · exact ok_root_3_4_7_b12_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10598)
            · exact ok_root_3_4_7_b12_b2
            · exact ok_root_3_4_7_b12_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10633)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10632)
            · exact ok_root_3_4_7_b12_b4
            · exact ok_root_3_4_7_b12_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10666)
            · exact ok_root_3_4_7_b12_b6
            · exact ok_root_3_4_7_b12_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10697)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10695)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10694)
            · exact ok_root_3_4_7_b12_b8
            · exact ok_root_3_4_7_b12_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10696)
            · exact ok_root_3_4_7_b12_b10
            · exact ok_root_3_4_7_b12_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10699)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10698)
            · exact ok_root_3_4_7_b12_b12
            · exact ok_root_3_4_7_b12_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10700)
            · exact ok_root_3_4_7_b12_b14
            · exact ok_root_3_4_7_b12_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10868)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10801)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10735)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10734)
            · exact ok_root_3_4_7_b12_b16
            · exact ok_root_3_4_7_b12_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10768)
            · exact ok_root_3_4_7_b12_b18
            · exact ok_root_3_4_7_b12_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10803)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10802)
            · exact ok_root_3_4_7_b12_b20
            · exact ok_root_3_4_7_b12_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10836)
            · exact ok_root_3_4_7_b12_b22
            · exact ok_root_3_4_7_b12_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10960)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10896)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10895)
            · exact ok_root_3_4_7_b12_b24
            · exact ok_root_3_4_7_b12_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10929)
            · exact ok_root_3_4_7_b12_b26
            · exact ok_root_3_4_7_b12_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10962)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10961)
            · exact ok_root_3_4_7_b12_b28
            · exact ok_root_3_4_7_b12_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10993)
            · exact ok_root_3_4_7_b12_b30
            · exact ok_root_3_4_7_b12_b31

private theorem ok_root_3_4_7_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.r T4_4.l T5_7.r suffix10994 = some suffix11009 := by decide +kernel

private theorem ok_root_3_4_7_b14_b0 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.r.l T5_7.l.l suffix11010 = some suffix11043 := by decide +kernel

private theorem ok_root_3_4_7_b14_b1 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.r.l T5_7.l.r suffix11043 = some suffix11076 := by decide +kernel

private theorem ok_root_3_4_7_b14_b2 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.r.r T5_7.l.l suffix11076 = some suffix11077 := by decide +kernel

private theorem ok_root_3_4_7_b14_b3 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.l T4_4.r.r T5_7.l.r suffix11077 = some suffix11094 := by decide +kernel

private theorem ok_root_3_4_7_b14_b4 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.r.l T5_7.l.l suffix11094 = some suffix11126 := by decide +kernel

private theorem ok_root_3_4_7_b14_b5 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.r.l T5_7.l.r suffix11126 = some suffix11159 := by decide +kernel

private theorem ok_root_3_4_7_b14_b6 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.r.r T5_7.l.l suffix11159 = some suffix11160 := by decide +kernel

private theorem ok_root_3_4_7_b14_b7 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.l T3_3.r.r T4_4.r.r T5_7.l.r suffix11160 = some suffix11161 := by decide +kernel

private theorem ok_root_3_4_7_b14_b8 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.r.l T5_7.l.l suffix11161 = some suffix11162 := by decide +kernel

private theorem ok_root_3_4_7_b14_b9 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.r.l T5_7.l.r suffix11162 = some suffix11163 := by decide +kernel

private theorem ok_root_3_4_7_b14_b10 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.r.r T5_7.l.l suffix11163 = some suffix11164 := by decide +kernel

private theorem ok_root_3_4_7_b14_b11 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.l T4_4.r.r T5_7.l.r suffix11164 = some suffix11165 := by decide +kernel

private theorem ok_root_3_4_7_b14_b12 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.r.l T5_7.l.l suffix11165 = some suffix11166 := by decide +kernel

private theorem ok_root_3_4_7_b14_b13 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.r.l T5_7.l.r suffix11166 = some suffix11167 := by decide +kernel

private theorem ok_root_3_4_7_b14_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.r.r T5_7.l.l suffix11167 = some suffix11168 := by decide +kernel

private theorem ok_root_3_4_7_b14_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.l.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.l T2_4.r.r T3_3.r.r T4_4.r.r T5_7.l.r suffix11168 = some suffix11169 := by decide +kernel

private theorem ok_root_3_4_7_b14_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.r.l T5_7.l.l suffix11169 = some suffix11202 := by decide +kernel

private theorem ok_root_3_4_7_b14_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.r.l T5_7.l.r suffix11202 = some suffix11235 := by decide +kernel

private theorem ok_root_3_4_7_b14_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.r.r T5_7.l.l suffix11235 = some suffix11236 := by decide +kernel

private theorem ok_root_3_4_7_b14_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.l T4_4.r.r T5_7.l.r suffix11236 = some suffix11237 := by decide +kernel

private theorem ok_root_3_4_7_b14_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.r.l T5_7.l.l suffix11237 = some suffix11270 := by decide +kernel

private theorem ok_root_3_4_7_b14_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.r.l T5_7.l.r suffix11270 = some suffix11271 := by decide +kernel

private theorem ok_root_3_4_7_b14_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.r.r T5_7.l.l suffix11271 = some suffix11272 := by decide +kernel

private theorem ok_root_3_4_7_b14_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.l.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.l T3_3.r.r T4_4.r.r T5_7.l.r suffix11272 = some suffix11273 := by decide +kernel

private theorem ok_root_3_4_7_b14_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.r.l T5_7.l.l suffix11273 = some suffix11290 := by decide +kernel

private theorem ok_root_3_4_7_b14_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.r.l T5_7.l.r suffix11290 = some suffix11291 := by decide +kernel

private theorem ok_root_3_4_7_b14_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.r.r T5_7.l.l suffix11291 = some suffix11292 := by decide +kernel

private theorem ok_root_3_4_7_b14_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.l.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.l T4_4.r.r T5_7.l.r suffix11292 = some suffix11293 := by decide +kernel

private theorem ok_root_3_4_7_b14_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.r.l T5_7.l.l suffix11293 = some suffix11294 := by decide +kernel

private theorem ok_root_3_4_7_b14_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.l.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.r.l T5_7.l.r suffix11294 = some suffix11295 := by decide +kernel

private theorem ok_root_3_4_7_b14_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.l.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.r.r T5_7.l.l suffix11295 = some suffix11296 := by decide +kernel

private theorem ok_root_3_4_7_b14_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 1 (((((cfg.W0.add T1_7.l.r.v).add T2_4.r.r.v).add T3_3.r.r.v).add T4_4.r.r.v).add T5_7.l.r.v) T1_7.l.r T2_4.r.r T3_3.r.r T4_4.r.r T5_7.l.r suffix11296 = some suffix11297 := by decide +kernel

private theorem ok_root_3_4_7_b14 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.l T2_4.r T3_3.r T4_4.r T5_7.l suffix11009 = some suffix11297 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 1) T1_7.l T2_4.r T3_3.r T4_4.r T5_7.l suffix11010 = some suffix11297
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11169)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11161)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11094)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11076)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11043)
            · exact ok_root_3_4_7_b14_b0
            · exact ok_root_3_4_7_b14_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11077)
            · exact ok_root_3_4_7_b14_b2
            · exact ok_root_3_4_7_b14_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11159)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11126)
            · exact ok_root_3_4_7_b14_b4
            · exact ok_root_3_4_7_b14_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11160)
            · exact ok_root_3_4_7_b14_b6
            · exact ok_root_3_4_7_b14_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11165)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11163)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11162)
            · exact ok_root_3_4_7_b14_b8
            · exact ok_root_3_4_7_b14_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11164)
            · exact ok_root_3_4_7_b14_b10
            · exact ok_root_3_4_7_b14_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11167)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11166)
            · exact ok_root_3_4_7_b14_b12
            · exact ok_root_3_4_7_b14_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11168)
            · exact ok_root_3_4_7_b14_b14
            · exact ok_root_3_4_7_b14_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11273)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11237)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11235)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11202)
            · exact ok_root_3_4_7_b14_b16
            · exact ok_root_3_4_7_b14_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11236)
            · exact ok_root_3_4_7_b14_b18
            · exact ok_root_3_4_7_b14_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11271)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11270)
            · exact ok_root_3_4_7_b14_b20
            · exact ok_root_3_4_7_b14_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11272)
            · exact ok_root_3_4_7_b14_b22
            · exact ok_root_3_4_7_b14_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11293)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11291)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11290)
            · exact ok_root_3_4_7_b14_b24
            · exact ok_root_3_4_7_b14_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11292)
            · exact ok_root_3_4_7_b14_b26
            · exact ok_root_3_4_7_b14_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11295)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11294)
            · exact ok_root_3_4_7_b14_b28
            · exact ok_root_3_4_7_b14_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11296)
            · exact ok_root_3_4_7_b14_b30
            · exact ok_root_3_4_7_b14_b31

private theorem ok_root_3_4_7_b15 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.l.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.l T2_4.r T3_3.r T4_4.r T5_7.r suffix11297 = some suffix11346 := by decide +kernel

private theorem ok_root_3_4_7_b16 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.l T4_4.l T5_7.l suffix11346 = some suffix11372 := by decide +kernel

private theorem ok_root_3_4_7_b17 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.l T4_4.l T5_7.r suffix11372 = some suffix11373 := by decide +kernel

private theorem ok_root_3_4_7_b18 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.l T4_4.r T5_7.l suffix11373 = some suffix11388 := by decide +kernel

private theorem ok_root_3_4_7_b19 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.l T4_4.r T5_7.r suffix11388 = some suffix11389 := by decide +kernel

private theorem ok_root_3_4_7_b20 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.r T4_4.l T5_7.l suffix11389 = some suffix11405 := by decide +kernel

private theorem ok_root_3_4_7_b21 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.r T4_4.l T5_7.r suffix11405 = some suffix11406 := by decide +kernel

private theorem ok_root_3_4_7_b22 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.l T3_3.r T4_4.r T5_7.l suffix11406 = some suffix11421 := by decide +kernel

private theorem ok_root_3_4_7_b23 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.l.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.l T3_3.r T4_4.r T5_7.r suffix11421 = some suffix11432 := by decide +kernel

private theorem ok_root_3_4_7_b24 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.l T4_4.l T5_7.l suffix11432 = some suffix11529 := by decide +kernel

private theorem ok_root_3_4_7_b25 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_4.l T5_7.r suffix11529 = some suffix11530 := by decide +kernel

private theorem ok_root_3_4_7_b26 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_7.l suffix11530 = some suffix11545 := by decide +kernel

private theorem ok_root_3_4_7_b27 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.l.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.l T4_4.r T5_7.r suffix11545 = some suffix11546 := by decide +kernel

private theorem ok_root_3_4_7_b28 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.l suffix11546 = some suffix11714 := by decide +kernel

private theorem ok_root_3_4_7_b29 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.l.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.l T5_7.r suffix11714 = some suffix11725 := by decide +kernel

private theorem ok_root_3_4_7_b30 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.l.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.l suffix11725 = some suffix11774 := by decide +kernel

private theorem ok_root_3_4_7_b31 : binL cfg t2cfg (leafLH labs2 labT2 408) 2 (((((cfg.W0.add T1_7.r.v).add T2_4.r.v).add T3_3.r.v).add T4_4.r.v).add T5_7.r.v) T1_7.r T2_4.r T3_3.r T4_4.r T5_7.r suffix11774 = some suffix11801 := by decide +kernel

private theorem ok_root_3_4_7 : binL cfg t2cfg (leafLH labs2 labT2 408) 3 (((((cfg.W0.add T1_7.v).add T2_4.v).add T3_3.v).add T4_4.v).add T5_7.v) T1_7 T2_4 T3_3 T4_4 T5_7 suffix7587 = some suffix11801 := by
  apply KernelAtlas.X.SC175.ReplaySteps.descend
  · decide +kernel
  · decide +kernel
  · change kidsH cfg.W0 (binL cfg t2cfg (leafLH labs2 labT2 408) 2) T1_7 T2_4 T3_3 T4_4 T5_7 suffix7588 = some suffix11801
    unfold kidsH
    apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11346)
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10012)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8987)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8511)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8485)
            · exact ok_root_3_4_7_b0
            · exact ok_root_3_4_7_b1
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix8890)
            · exact ok_root_3_4_7_b2
            · exact ok_root_3_4_7_b3
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9380)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9364)
            · exact ok_root_3_4_7_b4
            · exact ok_root_3_4_7_b5
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix9844)
            · exact ok_root_3_4_7_b6
            · exact ok_root_3_4_7_b7
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10530)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10391)
            · exact ok_root_3_4_7_b8
            · exact ok_root_3_4_7_b9
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10515)
            · exact ok_root_3_4_7_b10
            · exact ok_root_3_4_7_b11
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11009)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix10994)
            · exact ok_root_3_4_7_b12
            · exact ok_root_3_4_7_b13
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11297)
            · exact ok_root_3_4_7_b14
            · exact ok_root_3_4_7_b15
    · unfold h2H
      apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11432)
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11389)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11373)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11372)
            · exact ok_root_3_4_7_b16
            · exact ok_root_3_4_7_b17
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11388)
            · exact ok_root_3_4_7_b18
            · exact ok_root_3_4_7_b19
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11406)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11405)
            · exact ok_root_3_4_7_b20
            · exact ok_root_3_4_7_b21
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11421)
            · exact ok_root_3_4_7_b22
            · exact ok_root_3_4_7_b23
      · unfold h3H
        apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11546)
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11530)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11529)
            · exact ok_root_3_4_7_b24
            · exact ok_root_3_4_7_b25
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11545)
            · exact ok_root_3_4_7_b26
            · exact ok_root_3_4_7_b27
        · unfold h4H
          apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11725)
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11714)
            · exact ok_root_3_4_7_b28
            · exact ok_root_3_4_7_b29
          · unfold h5H
            apply KernelAtlas.X.SC175.ReplaySteps.bind_some (mid := suffix11774)
            · exact ok_root_3_4_7_b30
            · exact ok_root_3_4_7_b31

private theorem ok_root_3_4_8 : run_root_3_4 T5_8 suffix11801 = some suffix11811 := by decide +kernel

private theorem ok_root_3_4_9 : run_root_3_4 T5_9 suffix11811 = some suffix11811 := by decide +kernel

private theorem ok_root_3_4_10 : run_root_3_4 T5_10 suffix11811 = some suffix11811 := by decide +kernel

private theorem ok_root_3_4_11 : run_root_3_4 T5_11 suffix11811 = some suffix11811 := by decide +kernel

private theorem ok_root_3_4 : run_root_3 T4_4 suffix5456 = some suffix11811 := by
  have h12 : allH [] run_root_3_4 suffix11811 = some suffix11811 := rfl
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

private theorem ok_root_3_5 : run_root_3 T4_5 suffix11811 = some suffix11894 := by decide +kernel

private theorem ok_root_3_6 : run_root_3 T4_6 suffix11894 = some suffix11896 := by decide +kernel

private theorem ok_root_3_7 : run_root_3 T4_7 suffix11896 = some suffix11896 := by decide +kernel

private theorem ok_root_3_8 : run_root_3 T4_8 suffix11896 = some suffix11896 := by decide +kernel

private theorem ok_root_3_9 : run_root_3 T4_9 suffix11896 = some suffix11896 := by decide +kernel

private theorem ok_root_3_10 : run_root_3 T4_10 suffix11896 = some suffix11896 := by decide +kernel

private theorem ok_root_3_11 : run_root_3 T4_11 suffix11896 = some suffix11896 := by decide +kernel

private theorem ok_root_3 : run_root T3_3 suffix2943 = some suffix11896 := by
  have h12 : allH [] run_root_3 suffix11896 = some suffix11896 := rfl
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

private theorem ok_root_4 : run_root T3_4 suffix11896 = some suffix12061 := by decide +kernel

private theorem ok_root_5 : run_root T3_5 suffix12061 = some suffix12085 := by decide +kernel

private theorem ok_root_6 : run_root T3_6 suffix12085 = some suffix12098 := by decide +kernel

private theorem ok_root_7 : run_root T3_7 suffix12098 = some suffix12109 := by decide +kernel

private theorem ok_root_8 : run_root T3_8 suffix12109 = some suffix12116 := by decide +kernel

private theorem ok_root_9 : run_root T3_9 suffix12116 = some suffix12131 := by decide +kernel

private theorem ok_root_10 : run_root T3_10 suffix12131 = some suffix12168 := by decide +kernel

private theorem ok_root_11 : run_root T3_11 suffix12168 = some suffix12181 := by decide +kernel

private theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_7.v).add T2_4.v) T1_7 T2_4 L3 L4 L5 suffix0 = some suffix12181 := by
  have h12 : allH [] run_root suffix12181 = some suffix12181 := rfl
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
theorem checked : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_4 L3 L4 L5 hints = true :=
  congrArg Option.isSome ok_root

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end NoFourMUBs.KernelAtlas.X.SC175.Replay07_04

namespace NoFourMUBs.KernelAtlas.X.SC175
open NoFourMUBs.KernelAtlas
theorem sub2_7_4 : subL cfg t2cfg (leafLH labs2 labT2 408) T1_7 T2_4 L3 L4 L5 hs_7_4 = true := by
  rw [Replay07_04.original]
  exact Replay07_04.checked
#print axioms sub2_7_4
run_cmd do
  for ax in ← Lean.collectAxioms ``sub2_7_4 do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
end NoFourMUBs.KernelAtlas.X.SC175
